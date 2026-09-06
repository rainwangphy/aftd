"""Service layer between the agents and the two sources of truth (SQLite + Lean).

Every mutation of the knowledge base goes through here, so the invariants live in
one place: names are unique, the graph stays acyclic, and nothing reaches status
`proved` without Lean having verified it and the axiom check having passed.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Iterable, Sequence

from .config import Config
from .lean import CheckResult, LeanEnv, banned_constructs, declared_names
from .store import Node, Store


@dataclass
class AddResult:
    ok: bool
    node: Node | None = None
    reason: str = ""


class KnowledgeBase:
    def __init__(self, cfg: Config, store: Store, env: LeanEnv, log=None):
        self.cfg = cfg
        self.store = store
        self.env = env
        self.log = log or (lambda m: None)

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

        is_definition = kind in (
            "def",
            "abbrev",
            "instance",
            "structure",
            "class",
            "inductive",
        )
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
            self._materialise(node)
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
        self._materialise(fresh)
        self.store.log(
            "kb",
            "node_proved",
            node.id,
            name=node.name,
            elapsed=check.elapsed,
            axioms=check.axioms,
        )
        return True

    def _materialise(self, node: Node) -> None:
        """Write the node's Lean module and refresh the project root import list."""
        deps = [d.name for d in self.store.direct_deps(node.id)]
        helpers = node.meta.get("helpers", "")
        if helpers:
            # Helper lemmas live in the same module, ahead of the main declaration.
            path = self.env.write_node_file(node, deps)
            text = path.read_text()
            marker = node.statement.strip().splitlines()[0]
            text = text.replace(marker, helpers.strip() + "\n\n" + marker, 1)
            path.write_text(text)
        else:
            self.env.write_node_file(node, deps)
        self.env.regenerate_root([n.name for n in self.store.nodes(status="proved")])

    # ------------------------------------------------------------- retiring
    def reject(self, node: Node, reason: str, agent: str = "manager") -> None:
        self.store.update(node.id, status="rejected", last_error=reason)
        self.env.remove_node_file(node.name)
        self.env.regenerate_root([n.name for n in self.store.nodes(status="proved")])
        self.store.log(agent, "node_rejected", node.id, name=node.name, reason=reason)

    # -------------------------------------------------------------- context
    def prover_context(self, node: Node) -> str:
        """The bounded context a prover sees.

        Direct dependencies contribute their *signature only* -- never their
        proofs. This is what keeps the prompt size flat as the knowledge base
        grows from ten theorems to a thousand.
        """
        parts: list[str] = []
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
