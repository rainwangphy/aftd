"""Service layer between the agents and the two sources of truth (SQLite + Lean).

Every mutation of the knowledge base goes through here, so the invariants live in
one place: names are unique, the graph stays acyclic, and nothing reaches status
`proved` without Lean having verified it and the axiom check having passed.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, replace
from typing import Sequence

from ..config import Config
from ..lean import (
    DEFINITION_KINDS,
    CheckResult,
    LeanEnv,
    banned_constructs,
    declared_names,
    name_overreach,
    rename_declaration,
)
from .store import Node, Store

_IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*[A-Za-z0-9_']|[A-Za-z_]")


@dataclass
class AddResult:
    ok: bool
    node: Node | None = None
    reason: str = ""


def doc_text(doc: str) -> str:
    """The text of a docstring, with any `/-- -/` the caller wrapped it in removed.

    `Node.source` supplies the delimiters itself and escapes `-/` inside the
    text, so a doc that arrives already wrapped becomes `/-- /-- ... - / -/`:
    two opened comments, one closed. Lean nests block comments, so the whole
    file is swallowed. Nothing catches it at insertion time either -- the proof
    is elaborated from the statement without the doc -- and it surfaces later as
    `replaying proved node <id> failed: unterminated comment`, with the node
    that carries the bad doc nowhere in the message.
    """
    doc = doc.strip()
    if doc.startswith("/--") and doc.endswith("-/"):
        doc = doc[3:-2].strip()
    return doc


OPEN_PROBLEM_NOTE = """\
### This node is an open problem

Nobody has proved this statement; it is here because the knowledge base is
trying to make progress on it. "It is open" is therefore not a finding, and
neither reporting it unreachable nor rejecting it moves anything. What moves it
is a partial result that Lean accepts and that the full proof would plausibly
pass through:

* the structural facts the definitions need before anything else can be said
  (how the recursion unfolds, what the aggregation means, invariants preserved
  by every move);
* special cases, including small instances -- if a definition is
  noncomputable, a computable mirror proved equal to it is what lets kernel
  `decide` settle a concrete case (`native_decide` stays banned);
* the provable half of a characterisation, or the statement under an extra
  hypothesis that the evidence suggests is the crux;
* a stronger statement about general positions that would make the target
  follow by induction.

Never weaken the target itself, and never present a special case as the
target. When you cannot finish, escalate with the lemmas that would get you
there.
"""


class KnowledgeBase:
    def __init__(self, cfg: Config, store: Store, env: LeanEnv, log=None):
        self.cfg = cfg
        self.store = store
        self.env = env
        self.log = log or (lambda m: None)
        self.last_rejection = ""

    @classmethod
    def open(cls, cfg: Config, store: Store, *, log=None) -> KnowledgeBase:
        """A knowledge base together with the Lean environment it feeds.

        Every fresh REPL session replays the proved nodes, and the list of those
        is the knowledge base's to give, so each needs the other: build both here
        rather than wiring the cycle by hand at every call site.
        """
        kb: KnowledgeBase
        env = LeanEnv(
            cfg,
            committed_log=lambda: kb.committed_log(),
            log=log,
            domain_of=store.domain_of_node,
        )
        kb = cls(cfg, store, env, log=log)
        return kb

    # ------------------------------------------------------------- REPL feed
    def committed_log(self) -> list[tuple[str, str]]:
        """Ordered (node_id, Lean source) for every proved node -- the REPL replay."""
        return [(n.id, n.source()) for n in self.store.proved_in_order()]

    # ------------------------------------------------------------- insertion
    def add_declaration(
        self,
        *,
        name: str,
        kind: str,
        topic: str,
        statement: str,
        body: str = "",
        informal: str = "",
        doc: str = "",
        depends_on: Sequence[str] = (),
        depth: int = 0,
        interest: float = 0.0,
        origin: str = "",
        meta: dict | None = None,
        verify: bool = True,
    ) -> AddResult:
        name = name.strip()
        statement = statement.strip().rstrip(":=").rstrip()
        body = (body or "").strip()
        doc = doc_text(doc)

        if not name or not statement:
            return AddResult(False, reason="name and statement are required")
        if not topic:
            return AddResult(
                False, reason="a topic is required (see the coverage report)"
            )
        if self.store.name_taken(name):
            return AddResult(False, reason=f"'{name}' is already a knowledge-base node")
        src_probe = f"{statement} {body}" if body else f"{statement} := by sorry"
        bad = banned_constructs(src_probe)
        if bad:
            return AddResult(False, reason="; ".join(bad))
        names = declared_names(src_probe)
        if name not in names:
            return AddResult(
                False,
                reason=(
                    f"the declaration defines {names or '(nothing)'}, not '{name}'"
                ),
            )

        # Resolve dependencies before touching Lean, so a typo fails cheaply.
        dep_nodes: list[Node] = []
        for d in depends_on:
            n = self.store.by_name(d.strip())
            if n is None:
                return AddResult(False, reason=f"unknown dependency '{d}'")
            if n.status == "rejected":
                return AddResult(False, reason=f"dependency '{d}' was rejected")
            dep_nodes.append(n)

        is_definition = kind in DEFINITION_KINDS
        if verify:
            check = self.env.elaborate(
                src_probe,
                allow_sorry=not is_definition,
                check_axioms=[name] if is_definition else [],
            )
            if not check.ok:
                return AddResult(False, reason="does not elaborate:\n" + check.report())
            if is_definition and not check.verified:
                return AddResult(
                    False, reason="definition is not axiom-clean:\n" + check.report()
                )
            if self.env.name_is_free(name) is False and not self.store.by_name(name):
                return AddResult(
                    False,
                    reason=(
                        f"'{name}' already exists in Mathlib; pick another name or reuse it"
                    ),
                )

        status = "proved" if (is_definition and verify) else "stated"
        node = self.store.add_node(
            name=name,
            kind=kind,
            topic=topic,
            statement=statement,
            proof=body if is_definition else "",
            informal=informal,
            doc=doc,
            status=status,
            depth=depth,
            interest=interest,
            origin=origin,
            meta=meta or {},
        )
        for d in dep_nodes:
            try:
                self.store.add_edge(d.id, node.id)
            except ValueError as e:
                self.store.update(
                    node.id, status="rejected", last_error=f"dependency cycle: {e}"
                )
                return AddResult(False, reason=str(e))
        if status == "proved":
            self._record_used_nodes(node, node.source())
            fresh = self.store.get(node.id) or node
            self.materialise(fresh)
            offline = self.offline_check(fresh)
            if offline is not None:
                self.store.update(node.id, status="rejected", last_error=offline)
                self.env.remove_node_file(node.name)
                self.env.regenerate_root(
                    [n.name for n in self.store.nodes(status="proved")]
                )
                return AddResult(False, reason=offline)
        self.store.log(
            origin or "kb",
            "node_added",
            node.id,
            name=name,
            kind=kind,
            topic=topic,
            status=status,
            deps=[d.name for d in dep_nodes],
        )
        return AddResult(True, node=self.store.get(node.id))

    # ------------------------------------------------------- dependency edges
    def _record_used_nodes(self, node: Node, source: str) -> list[str]:
        """Add edges for knowledge-base declarations the source actually uses.

        The REPL holds *every* proved declaration in one environment, so a proof
        can name any of them whether or not the DAG records the dependency. The
        offline module, though, imports only what the DAG records -- so a proof
        that reaches for an unrecorded lemma passes the REPL and then fails
        `lake build` with "unknown identifier". That breaks the one guarantee the
        generated modules exist to provide, and it breaks it silently, long after
        the node was marked proved.

        Nothing about this is a judgement call: what a proof references is a
        fact about its text. So the edges are recorded from the text rather than
        from what the agent remembered to declare.
        """
        used: dict[str, Node] = {}
        # A node can be named `CatchUpOutcome.neg`, and a proof can reach it as
        # `CatchUpOutcome.neg`, as `neg` inside `open CatchUpOutcome`, or as
        # `o.neg` by dot notation -- the last never spells the name at all. So
        # every dotted identifier counts whole and segment by segment, and a
        # dotted node also counts when its last component follows a `.`. An
        # edge too many costs an import; an edge too few fails `lake build`.
        candidates: list[str] = []
        for ident in _IDENT.findall(source):
            candidates.append(ident)
            if "." in ident:
                candidates.extend(p for p in ident.split(".") if p)
        idents = set(candidates)
        for n in self.store.nodes(status="proved"):
            if "." not in n.name:
                continue
            space, field_ = n.name.rsplit(".", 1)
            # `x.neg` alone is not evidence: a CNF literal has a `neg` too. It
            # counts when the namespace's type is also named in the source.
            if space.rsplit(".", 1)[-1] in idents and re.search(
                r"\." + re.escape(field_) + r"(?![A-Za-z0-9_'])", source
            ):
                candidates.append(n.name)
        for ident in dict.fromkeys(candidates):
            if ident == node.name:
                continue
            dep = self.store.by_name(ident)
            if dep is not None and dep.status == "proved":
                used[dep.id] = dep
        known = {d.id for d in self.store.direct_deps(node.id)}
        added = []
        for dep in used.values():
            if dep.id in known or dep.id == node.id:
                continue
            try:
                self.store.add_edge(dep.id, node.id)
                added.append(dep.name)
            except ValueError:
                # A cycle here would mean the dependency is not really proved
                # ahead of this node; leave the graph alone and say nothing was
                # added, so the offline build surfaces it rather than the DAG
                # quietly acquiring a bad edge.
                self.log(f"kb: refused cycle-forming edge {dep.name} -> {node.name}")
        return added

    # -------------------------------------------------------------- proving
    def verify_proof(self, node: Node, proof: str, helpers: str = "") -> CheckResult:
        """Elaborate a candidate proof against the current environment."""
        proof = proof.strip()
        if not proof.startswith((":=", "where", "|")):
            proof = ":= " + proof
        source = (
            f"{helpers.strip()}\n\n{node.statement.strip()} {proof}"
            if helpers.strip()
            else f"{node.statement.strip()} {proof}"
        )
        names = declared_names(source)
        return self.env.elaborate(source, check_axioms=names)

    def accept_proof(
        self,
        node: Node,
        proof: str,
        helpers: str = "",
        check: CheckResult | None = None,
    ) -> bool:
        check = check or self.verify_proof(node, proof, helpers)
        if not check.verified:
            return False
        proof = proof.strip()
        if not proof.startswith((":=", "where", "|")):
            proof = ":= " + proof
        full_proof = proof
        meta = dict(node.meta)
        if helpers.strip():
            meta["helpers"] = helpers.strip()
        self.store.update(
            node.id,
            proof=full_proof,
            status="proved",
            last_error="",
            axioms=", ".join(sorted({a for v in check.axioms.values() for a in v})),
            meta=meta,
        )
        fresh = self.store.get(node.id)
        assert fresh is not None
        # Before materialising: the module's imports are generated from the
        # edges, so they have to be right first.
        added = self._record_used_nodes(fresh, fresh.source())
        if added:
            fresh = self.store.get(node.id) or fresh
            self.log(
                f"kb: {node.name} also uses {', '.join(added)}; recorded the edge(s)"
            )
        self.materialise(fresh)
        offline = self.offline_check(fresh)
        if offline is not None:
            # Retract before anything replays it: the REPL syncs lazily, so the
            # session has not applied this node yet.
            self.store.update(
                node.id,
                proof="",
                status=node.status if node.status != "proved" else "stated",
                axioms="",
                last_error=offline,
                meta=dict(node.meta),
            )
            self.env.remove_node_file(node.name)
            self.env.regenerate_root([n.name for n in self.store.nodes(status="proved")])
            self.store.log("kb", "offline_rejected", node.id, name=node.name)
            self.last_rejection = offline
            return False
        self.store.log(
            "kb",
            "node_proved",
            node.id,
            name=node.name,
            elapsed=check.elapsed,
            axioms=check.axioms,
        )
        return True

    def offline_check(self, node: Node) -> str | None:
        """Build the node's module with `lake build`; the failure report, or None."""
        if not self.cfg.offline_gate:
            return None
        ok, output = self.env.lake_build(
            [self.env.node_module(node.name)], timeout=self.cfg.offline_gate_timeout
        )
        if ok:
            return None
        errors = "\n".join(l for l in output.splitlines() if "error" in l)
        return (
            "OFFLINE BUILD REJECTED: the REPL accepted this proof but `lake build` "
            "of its module failed, so it is not a proof. Typical causes: a proof "
            "that depends on the REPL session (e.g. restating a `match` from a "
            "definition and rewriting with it -- the offline build makes a fresh "
            "matcher, so the rewrite finds nothing; reason about the definition "
            "through lemmas about it instead), or a dependency used without being "
            "named.\n" + (errors or output)[-3000:]
        )

    def materialise(self, node: Node) -> None:
        """Write the node's Lean module and refresh the project root import list."""
        deps = [d.name for d in self.store.direct_deps(node.id)]
        # `Node.source()` is the one composition -- helpers included -- so the
        # module on disk, the REPL replay, and what Lean actually verified all
        # agree. They used to be assembled three different ways.
        self.env.write_node_file(node, deps)
        self.env.regenerate_root([n.name for n in self.store.nodes(status="proved")])

    # -------------------------------------------------------------- renaming
    def rename(
        self,
        node: Node,
        new_name: str,
        *,
        statement: str = "",
        proof: str = "",
        informal: str = "",
        doc: str = "",
        reason: str = "",
        agent: str = "manager",
    ) -> AddResult:
        """Rename a node, re-verifying that it still holds under the new name.

        A name is a claim about content, so correcting one is a real edit, not a
        string substitution: the declaration inside the Lean source, the module
        on disk, the project's import list and the live REPL environment all
        carry the old name. `statement` and `proof` may be supplied to rewrite
        the binders too -- a schematic theorem whose binders are called `P` and
        `NP` misleads much as its name did -- and whatever comes out is put back
        through Lean before anything is committed. A rename that does not
        re-verify is refused.

        Nodes that something else depends on are refused outright: their proofs
        may name this one, and rewriting someone else's proof is not a rename.
        """
        new_name = new_name.strip()
        if not new_name or new_name == node.name:
            return AddResult(False, reason="a different, non-empty name is required")
        if self.store.name_taken(new_name):
            return AddResult(False, reason=f"'{new_name}' is already a node")
        if self.env.name_is_free(new_name) is False:
            return AddResult(False, reason=f"'{new_name}' already exists in Mathlib")
        users = self.store.dependents(node.id)
        if users:
            return AddResult(
                False,
                reason=(
                    f"'{node.name}' is used by "
                    f"{', '.join(u.name for u in users)}; their proofs may name it, "
                    f"so renaming it here would break them. Retire it instead, or "
                    f"rename them first."
                ),
            )

        new_statement = statement.strip() or rename_declaration(
            node.statement, new_name
        )
        new_statement = new_statement.rstrip(":=").rstrip()
        new_proof = proof.strip() or node.proof.strip()
        if declared_names(f"{new_statement} := by sorry")[:1] != [new_name]:
            return AddResult(
                False,
                reason=f"the statement given declares "
                f"{declared_names(f'{new_statement} := by sorry') or '(nothing)'}, "
                f"not '{new_name}'",
            )
        over = name_overreach(new_name, new_statement)
        if over:
            return AddResult(
                False,
                reason=(
                    f"'{new_name}' still names {', '.join(sorted(set(over)))}, which "
                    f"the statement quantifies over -- that is the problem being fixed"
                ),
            )

        probe = replace(
            node,
            name=new_name,
            statement=new_statement,
            proof=new_proof,
            doc=doc_text(doc) or node.doc,
        )
        was_proved = node.status == "proved"
        if was_proved:
            check = self.env.elaborate(probe.source(), check_axioms=[new_name])
            if not check.verified:
                return AddResult(
                    False,
                    reason="renamed declaration is not axiom-clean:\n" + check.report(),
                )
        else:
            check = self.env.elaborate(f"{new_statement} := by sorry", allow_sorry=True)
            if not check.ok:
                return AddResult(
                    False,
                    reason="renamed statement does not elaborate:\n" + check.report(),
                )

        old_name = node.name
        meta = dict(node.meta)
        # Kept so the old name stays findable: anyone who cited it, or who reads
        # a log mentioning it, needs to be able to follow it here.
        meta["renamed_from"] = list(meta.get("renamed_from") or []) + [
            {"name": old_name, "reason": reason}
        ]
        self.store.update(
            node.id,
            name=new_name,
            statement=new_statement,
            proof=new_proof,
            informal=informal.strip() or node.informal,
            doc=doc_text(doc) or node.doc,
            meta=meta,
        )
        # The old module has to go before the new one is written, or `lake build`
        # compiles both and the root import list keeps a file nothing produces.
        self.env.remove_node_file(old_name)
        fresh = self.store.get(node.id)
        assert fresh is not None
        if fresh.status == "proved":
            self.materialise(fresh)
        else:
            self.env.regenerate_root(
                [n.name for n in self.store.nodes(status="proved")]
            )
        self.store.log(
            agent, "node_renamed", node.id, old=old_name, new=new_name, reason=reason
        )
        return AddResult(True, node=fresh)

    # ------------------------------------------------------------- retiring
    def reject(self, node: Node, reason: str, agent: str = "manager") -> bool:
        """Retire a node. Returns False when it was parked instead.

        An open problem is not wrong for being out of reach: retiring it as
        `rejected` would tell the site's readers the statement was refused. It
        is parked as `stuck` -- "needs help" -- and leaves the prove queue until
        someone unparks it.
        """
        if node.meta.get("open_problem"):
            meta = dict(node.meta)
            meta["parked"] = True
            self.store.update(node.id, status="stuck", last_error=reason, meta=meta)
            self.store.log(agent, "node_parked", node.id, name=node.name, reason=reason)
            return False
        self.store.update(node.id, status="rejected", last_error=reason)
        self.env.remove_node_file(node.name)
        self.env.regenerate_root([n.name for n in self.store.nodes(status="proved")])
        self.store.log(agent, "node_rejected", node.id, name=node.name, reason=reason)
        return True

    # -------------------------------------------------------------- context
    def prover_context(self, node: Node) -> str:
        """The bounded context a prover sees.

        Direct dependencies contribute their *signature only* -- never their
        proofs. This is what keeps the prompt size flat as the knowledge base
        grows from ten theorems to a thousand.
        """
        parts: list[str] = []
        if node.meta.get("open_problem"):
            parts.append(OPEN_PROBLEM_NOTE)
        deps = self.store.direct_deps(node.id)
        if deps:
            parts.append(
                "### Declarations this node depends on (already proved, in scope)"
            )
            for d in deps[: self.cfg.max_dep_signatures]:
                parts.append(f"-- {d.informal.strip()}" if d.informal else "")
                parts.append(d.statement.strip())
                parts.append("")
        related = [
            n
            for n in self.store.search(node.topic, limit=self.cfg.max_retrieved_nodes)
            if n.status == "proved"
            and n.id != node.id
            and n.id not in {d.id for d in deps}
        ]
        if related:
            parts.append("### Other proved declarations in this topic (also in scope)")
            for n in related:
                parts.append(f"{n.name} : {n.informal.strip()[:120]}")
            parts.append("")
        if node.meta.get("plan"):
            parts.append("### Proof plan recorded when this node was created")
            parts.append(str(node.meta["plan"]))
            parts.append("")
        if node.last_error:
            parts.append("### What went wrong on the previous attempt")
            parts.append(node.last_error[:3000])
        return "\n".join(parts)
