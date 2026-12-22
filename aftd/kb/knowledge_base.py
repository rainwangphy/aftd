"""Service layer between the agents and the two sources of truth (SQLite + Lean).

Every mutation of the knowledge base goes through here, so the invariants live in
one place: names are unique, the graph stays acyclic, and nothing reaches status
`proved` without Lean having verified it and the axiom check having passed.
"""

from __future__ import annotations

import fcntl
import re
import time
from dataclasses import dataclass, replace
from functools import cached_property
from typing import Callable, Sequence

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
from ..lean.source import (module_suffix, name_anonymous_local_instances, negation_prop,
                           prepend_helpers, private_name_collisions, rename_replay_private_names,
                           type_fingerprint)
from .curriculum import install as install_curriculum
from .memory import FINAL, Memory, classify_reason
from .store import _DECL_KEYWORD, BODYLESS_KINDS, Node, Store, join_body

# The comment `write_node_file` puts after the imports.
_MODULE_DOC = re.compile(r"/-!.*?-/", re.S)

_IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*[A-Za-z0-9_']|[A-Za-z_]")


def _commands_only(text: str) -> str:
    """`text` without its comments and the declarations in it that have a
    name: `open`, `variable`, `notation` and unnamed instances stay. Lean
    reports what a named one uses."""
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    text = re.sub(r"--[^\n]*", " ", text)
    # A command starts in the first column; what it goes on with is indented.
    chunks = re.split(r"(?m)^(?=[^\s|:)}\]])", text)
    return "".join(c for c in chunks if not declared_names(c))


def context_prefix(node: Node, *, commands_only: bool = False) -> str:
    """What a node's source has in front of its declaration: the helpers
    (notation, helper lemmas) and the `... in` commands of its statement
    (`open`, `variable`, `set_option`). After `open GS in`, `Preferences`
    there is `GS.Preferences`, so each name is also written out under each
    opened namespace. `commands_only` leaves the helper declarations out."""
    stmt = node.statement or ""
    m = _DECL_KEYWORD.search(stmt)
    head = stmt[: m.start(1)] if m else ""
    helpers = (node.meta or {}).get("helpers") or ""
    text = f"{_commands_only(helpers) if commands_only else helpers}\n{head}"
    # `variable {F : Type*} [Field F]` binds `F`; it names nothing, there or
    # after.
    bound = {x for g in _BINDER_NAMES.findall(text) for x in g.split()}
    if bound:
        text = re.sub(r"(?<![\w.'])(?:" + "|".join(map(re.escape, sorted(bound))) + r")(?![\w'])",
                      " ", text)
    spaces = opened_namespaces(text)
    if spaces:
        idents = set(_IDENT.findall(text))
        text += "\n" + " ".join(f"{ns}.{x}" for ns in spaces for x in sorted(idents))
    return text


# The names a binder group introduces: `{N U : Type*}`, `(A : MatrixGame I J ℝ)`,
# `[IST : IndexedLOrder I T]`, up to the colon.
_BINDER_NAMES = re.compile(r"[({\[⦃]\s*([^:(){}\[\]⦃⦄\n]*?)\s*:(?!=)")


def opened_namespaces(text: str) -> list[str]:
    """The namespaces `open A B in`, and a helper's plain `open A B`, open."""
    out: list[str] = []
    for m in re.finditer(r"(?m)^\s*open\s+(?:scoped\s+)?([^\n]*?)(?:\s+in)?\s*$", text):
        out += [w for w in m.group(1).split() if re.fullmatch(r"[A-Za-z_][\w.']*", w)]
    return list(dict.fromkeys(out))


# What can be needed to elaborate a declaration and still be absent from its
# term: a `simp` lemma closed by `rfl`, a coercion instance unfolded away.
_TRACELESS_KINDS = ("theorem", "lemma", "instance")
# What Lean generates under a declaration's name.
_GENERATED = re.compile(r"(?:proof|match|eq|_?sunfold|_unfold|_simp|_auxLemma|_cstage|_spec|_rarg|_lambda)(?:_\d+)?|_.*|eq_def|induct|mutual_induct|fun_cases")
# What Lean makes once per type and reuses: a later declaration elaborated in
# the same REPL session (where nothing is elaborated in the background) takes
# `foo._simp_1`, `foo.proof_1` or `foo.match_1` made for an earlier one instead
# of its own. In the term it reads as a use of `foo`; it is none, and in its
# own module the declaration makes its own.
_SHARED_AUX = re.compile(r"_?proof_\d+(?:_\d+)*|_simp_\d+(?:_\d+)*|match_\d+|_auxLemma")


def shared_aux(const: str) -> bool:
    return any(_SHARED_AUX.fullmatch(p) for p in const.split(".")[1:])


@dataclass
class AddResult:
    ok: bool
    node: Node | None = None
    reason: str = ""


@dataclass
class Queued:
    """A node whose module waits for the batch's `lake build` (`defer_offline`)."""

    node: Node  # as it will stand once built: its proof, its meta
    passed: Callable[[], None]
    failed: Callable[[str], None]

    @cached_property
    def helper_names(self) -> frozenset[str]:
        return frozenset(declared_names((self.node.meta or {}).get("helpers") or ""))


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


def proof_source(statement: str, proof: str, helpers: str = "") -> str:
    """Helpers, then the statement with its proof: what Lean checks."""
    proof = proof.strip()
    if not proof.startswith((":=", "where", "|")):
        proof = ":= " + proof
    decl = join_body(statement.strip(), proof)
    return f"{helpers.strip()}\n\n{decl}" if helpers.strip() else decl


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
        self.last_proof_retained = False
        self.memory = Memory(cfg, store)
        # None: each module is built when its node is accepted. A list: the
        # modules waiting for `flush_offline`, in the order they were accepted.
        self._queued: list[Queued] | None = None

    @classmethod
    def open(cls, cfg: Config, store: Store, *, log=None) -> KnowledgeBase:
        """A knowledge base together with the Lean environment it feeds.

        Every fresh REPL session replays the proved nodes, and the list of those
        is the knowledge base's to give, so each needs the other: build both here
        rather than wiring the cycle by hand at every call site.
        """
        # A node's module path comes from its topic's domain. A topic the
        # database has not registered yet (one the curriculum just gained)
        # would put the module under `AFTD.Kb` with no domain, and later, once
        # registered, the root would look for it somewhere else.
        install_curriculum(store)
        kb: KnowledgeBase
        env = LeanEnv(
            cfg,
            committed_log=lambda: kb.committed_log(),
            log=log,
            domain_of=store.domain_of_node,
            compiled_log=lambda: kb.compiled_log(),
        )
        kb = cls(cfg, store, env, log=log)
        return kb

    # ------------------------------------------------------------- REPL feed
    def committed_log(self) -> list[tuple[str, str]]:
        """Ordered (node_id, Lean source) for every proved node -- the REPL replay.

        Nodes waiting for their batch's build come last, in the order they were
        accepted, so what comes after them in the batch can use them. Once they
        are proved they are in the same place, and the session keeps going.
        One the agents' prover proved meanwhile is among the proved already:
        replayed twice, it would be `already declared`.
        """
        log = [(n.id, n.source()) for n in self.store.proved_in_order()]
        seen = {i for i, _ in log}
        return log + [(q.node.id, q.node.source()) for q in self._queued or []
                      if q.node.id not in seen]

    def compiled_log(self) -> list[tuple[str, str, str]]:
        """(node id, source, module) for the longest prefix of the proved nodes,
        in replay order, whose module on disk is what `materialise` would
        write for it now. A requested helper that became proved later need not
        be imported by an unchanged proof that built without it. The existing
        imports must all be declared dependencies, and the mandatory offline
        build still checks every module. Changed code ends the prefix. During
        the locked preload build only, stale import headers may be reconciled
        with the store; a plain lookup leaves them untouched and ends the
        prefix. The module comment and import order do not matter."""
        def code(text: str) -> tuple[frozenset[str], str]:
            lines = _MODULE_DOC.sub("", text, count=1).strip().split("\n")
            k = 0
            while k < len(lines) and (lines[k].startswith("import ") or not lines[k].strip()):
                k += 1
            return frozenset(l for l in lines[:k] if l.strip()), "\n".join(lines[k:]).strip()

        out = []
        prefix_modules: set[str] = set()
        for n in self.store.proved_in_order():
            path = self.env.node_path(n.name)
            deps = self._module_deps(n)
            try:
                actual_text = path.read_text()
                actual = code(actual_text)
                expected_text = self.env.node_text(n, deps)
                expected = code(expected_text)
                if actual[1] != expected[1]:
                    # Another proof than the store's (a raced accept): during
                    # the locked preload build only, rewritten from the store.
                    if not self.env.repair_preload_body(path, expected_text, actual_text,
                                                        prefix_modules):
                        break
                elif not actual[0] <= expected[0]:
                    if not self.env.repair_preload_imports(path, expected_text, actual_text):
                        break
            except OSError:
                break
            out.append((n.id, n.source(), self.env.node_module(n.name)))
            prefix_modules.add(out[-1][2])
        return out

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
        override_memory: str = "",
        strength: str = "",
    ) -> AddResult:
        """Insert a declaration, through every gate.

        `strength` is who will prove it ("agents" or "claude"; by default
        "claude" for an operator's insertion): a statement the agents failed
        on may come back for a stronger prover. `override_memory` -- a reason,
        recorded on the node -- lets an operator past a memory refusal.
        """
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
        if not isinstance(kind, str) or kind not in DEFINITION_KINDS | {"theorem", "lemma"}:
            return AddResult(False, reason=f"unsupported declaration kind {kind!r}")
        if body and kind not in DEFINITION_KINDS:
            return AddResult(False, reason="body is only for definitions; use proof for a theorem")
        if self.store.name_taken(name):
            old = self.store.by_name(name)
            if old is not None and old.status == "rejected":
                return AddResult(
                    False,
                    reason=f"'{name}' was retired ({old.last_error[:300] or 'no reason recorded'}); "
                    f"a retired name is not reused",
                )
            return AddResult(False, reason=f"'{name}' is already a knowledge-base node")
        owner = self.store.module_owner(name)
        if owner:
            return AddResult(False, reason=f"'{name}' would share the Lean module of '{owner}'; "
                             f"pick a name that differs by more than case or underscores")
        meta = dict(meta or {})
        strength = strength or ("claude" if origin.startswith("operator") else "agents")
        fp = self.memory.fingerprint_of(kind, statement, body)
        meta["fingerprint"] = fp
        refusal, retry = self._memory_gate(
            name, fp, "", strength, override_memory, origin, meta
        )
        if refusal:
            return AddResult(False, reason=refusal)
        src_probe = (join_body(statement, body) if body
                     else statement if kind in BODYLESS_KINDS else f"{statement} := by sorry")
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
        probe = None
        # What goes before the declaration in its source (`Node.source`): an
        # import's notation commands, without which it does not parse.
        helpers = (meta.get("helpers") or "").strip()
        if verify:
            helpers = name_anonymous_local_instances(helpers, name)
            check = self._elaborate_candidate(
                f"{helpers}\n\n{src_probe}" if helpers else src_probe,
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
            if not is_definition and self.cfg.memory_elab_fingerprint:
                elab = self._elab_fp(statement)
                if elab:
                    meta["elab_fp"] = elab
                    if retry is None:
                        refusal, retry = self._memory_gate(
                            name, fp, elab, strength, override_memory, origin, meta,
                            statement=statement,
                        )
                        if refusal:
                            return AddResult(False, reason=refusal)
            if not is_definition:
                probe = self._triviality(name, kind, topic, statement, informal, meta,
                                         override_memory, origin)
                if isinstance(probe, str):
                    return AddResult(False, reason=probe)

        status = "proved" if (is_definition and verify) else "stated"
        node = self.store.add_node(
            name=name,
            kind=kind,
            topic=topic,
            statement=statement,
            proof=body if is_definition else "",
            informal=informal,
            doc=doc,
            # A definition becomes proved only once its module builds offline.
            # Until then `proposed`: out of the Prover's queue, and out of the
            # startup sweep that resets `proving` claims to `stated`.
            status="proposed" if status == "proved" else status,
            depth=depth,
            interest=interest,
            origin=origin,
            meta=meta,
        )
        if retry is not None:
            self.memory.admit_retry(retry)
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
            offline = self._gate_definition(self.store.get(node.id) or node)
            if offline is not None:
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
        # Not in a batch build (`defer_offline`): its caller settles each node once.
        if verify and probe is None and not is_definition and not meta.get("lean_from") \
                and not meta.get("refutes") and self._queued is None:
            fresh = self.store.get(node.id) or node
            if fresh.status != "proved" and (hit := self._reuse_probe(fresh)) is not None:
                lemma, proof = hit
                if self.accept_proof(fresh, proof):
                    self.store.update(fresh.id, meta=dict(self.store.get(fresh.id).meta,
                                                          reused_from=lemma))
                    self.memory.record_attempt(
                        kind="prove", outcome="proved", node=fresh, agent="reuse_probe",
                        approach=f"an existing result closes it: {lemma} ({proof})")
                    return AddResult(True, node=self.store.get(node.id))
        if verify and probe is not None:
            # A trivial transcription of the literature: in, and proved now.
            fresh = self.store.get(node.id) or node
            if self.accept_proof(fresh, probe[2]):
                self.memory.record_attempt(
                    kind="prove", outcome="proved", node=fresh, agent="trivial_probe",
                    approach=f"{probe[1]}; proof {probe[2]}",
                )
        return AddResult(True, node=self.store.get(node.id))

    # ---------------------------------------------------------------- memory
    def _memory_gate(
        self, name: str, fp: str, elab: str, strength: str, override: str,
        origin: str, meta: dict, statement: str = "",
    ) -> tuple[str, str | None]:
        """(refusal, fingerprint admitted as a retry). Both empty: nothing known.

        A statement already live under another name is refused outright --
        there is nothing to retry. An import (`lean_from`) is never refused by
        memory. One memory has a verdict on is refused or
        admitted by `Memory.check`. Either refusal is recorded, so the rate of
        attempted repeats can be measured.
        """
        def same_type(other_statement: str, other_fp: str) -> bool:
            if other_fp == fp or not elab or not statement:
                return True
            compare = getattr(self.env, "same_elaborated_type", None)
            if compare is None:
                return True
            try:
                # A failed or inconclusive comparison must not unblock a repeat.
                return compare(statement, other_statement) is not False
            except Exception as e:
                self.log(f"kb: elaborated-type comparison failed: {e}")
                return True

        live = next((node for node in self.memory.live_duplicates(fp, elab)
                     if same_type(node.statement, self.memory.node_fp(node))), None)
        if live is not None and meta.get("lean_from"):
            # Another project's declaration that reads like one we have: two
            # files of it may each define `Literal V` the same way, and what
            # follows uses one of them by name. It is theirs to have twice;
            # the record says so.
            meta["same_statement_as"] = live.name
            self.store.log(origin or "kb", "import_same_statement", None, name=name,
                           same_as=live.name)
            live = None
        if live is not None:
            why = (
                f"this is the statement of `{live.name}` [{live.status}], up to names"
                f"{' and notation' if elab else ''}; it is not added twice"
            )
            self.memory.record_attempt(
                kind="propose", outcome="blocked", name=name, fingerprint=fp,
                agent=origin, failure_class="duplicate_of", error_excerpt=why,
            )
            return why, None
        if not self.cfg.memory_gate or meta.get("lean_from"):
            # Someone else's proof, compiled by our own Lean, is its own
            # evidence: what our agents failed on, or found trivial, is no
            # reason to refuse it.
            return "", None
        gate = self.memory.check(
            fingerprint=fp, elab_fp=elab, strength=strength, override=override,
            accept=(lambda row: same_type(row["statement"], row["fingerprint"])) if elab else None,
        )
        if gate is None:
            return "", None
        if not gate.allowed:
            self.memory.record_attempt(
                kind="propose", outcome="blocked", name=name, fingerprint=gate.fingerprint,
                agent=origin, failure_class=gate.verdict, error_excerpt=gate.reason,
            )
            self.store.log(origin or "kb", "memory_blocked", None, name=name,
                           fingerprint=gate.fingerprint, verdict=gate.verdict)
            return gate.reason, None
        meta["retry_of"] = gate.fingerprint
        meta["retry_reason"] = gate.reason
        if override.strip():
            meta["memory_override"] = override.strip()
        self.store.log(origin or "kb", "memory_retry", None, name=name,
                       fingerprint=gate.fingerprint, verdict=gate.verdict, why=gate.reason)
        return "", gate.fingerprint

    def _elab_fp(self, statement: str) -> str:
        fn = getattr(self.env, "elaborated_type", None)
        if fn is None:
            return ""
        try:
            text = fn(statement)
        except Exception as e:  # a fingerprint is an aid, never a gate failure
            self.log(f"kb: elaborated-type fingerprint failed: {e}")
            return ""
        return type_fingerprint(text) if text else ""

    def _reuse_candidates(self, node: Node, k: int) -> list[str]:
        """The proved theorems whose statements share the most identifiers
        with `node`'s (Jaccard on tokens), same topic first; at least 0.3."""
        from .memory import _similarity, _tokens
        mine = _tokens(node.statement) - {node.name.lower()}
        scored = []
        for n in self.store.nodes(status="proved"):
            if n.kind in DEFINITION_KINDS or n.name == node.name or n.meta.get("lean_from"):
                continue
            sim = _similarity(mine, _tokens(n.statement) - {n.name.lower()})
            if sim >= 0.3:
                scored.append((sim + (0.05 if n.topic == node.topic else 0), n.name))
        scored.sort(reverse=True)
        return [name for _, name in scored[:k]]

    def reuse_sweep(self, since: float, max_tries: int = 60) -> list[tuple[str, str]]:
        """The other direction of `_reuse_probe`: each theorem proved since
        `since` is tried on the statements still to prove that read most like
        it (similarity at least 0.5, `max_tries` in all, most similar first).
        One it closes is proved by it now. Returns (statement, lemma) pairs."""
        from .memory import _similarity, _tokens
        new = [n for n in self.store.nodes(status="proved")
               if n.updated_at >= since and n.kind not in DEFINITION_KINDS
               and not n.meta.get("lean_from")]
        if not new:
            return []
        todo = [n for n in self.store.nodes(status="stated") + self.store.nodes(status="stuck")
                if n.kind not in DEFINITION_KINDS and not n.meta.get("lean_from")
                and not n.meta.get("refutes")]
        toks = {n.name: _tokens(n.statement) - {n.name.lower()} for n in new + todo}
        pairs = sorted(((_similarity(toks[t.name], toks[x.name]), t, x)
                        for t in todo for x in new), key=lambda p: -p[0])
        out, tried = [], 0
        for sim, t, x in pairs:
            if sim < 0.5 or tried >= max_tries:
                break
            if any(o[0] == t.name for o in out):
                continue
            tried += 1
            hit = self._reuse_probe(t, [x.name])
            if hit is None:
                continue
            fresh = self.store.get(t.id)
            if fresh is None or fresh.status == "proved" or not self.accept_proof(fresh, hit[1]):
                continue
            self.store.update(t.id, meta=dict(self.store.get(t.id).meta, reused_from=x.name))
            self.memory.record_attempt(kind="prove", outcome="proved", node=fresh,
                                       agent="reuse_probe",
                                       approach=f"a result proved since closes it: {x.name} ({hit[1]})")
            out.append((t.name, x.name))
        return out

    def _reuse_probe(self, node: Node, cands: list[str] | None = None) -> tuple[str, str] | None:
        """(lemma, proof) when an existing proved theorem closes `node` at
        once, by `exact`, `simpa using`, or either with the knowledge base's
        definitions it mentions unfolded; None otherwise. Bounded by
        heartbeats; believed only when `#print axioms` vouches for it."""
        fn = getattr(self.env, "closes_by", None)
        if not self.cfg.reuse_probe or fn is None or node.kind in DEFINITION_KINDS:
            return None
        cands = cands or self._reuse_candidates(node, self.cfg.reuse_probe_candidates)
        if not cands:
            return None
        from .memory import _tokens
        defs = [n.name for n in self.store.nodes(status="proved")
                if n.kind in DEFINITION_KINDS and n.name.lower() in _tokens(node.statement)][:8]
        unfold = f"simp only [{', '.join(defs)}] at *; " if defs else ""

        def tactic(lemmas: list[str]) -> str:
            # The statement's binders are in context: the lemma is applied to
            # them, its hypotheses closed from theirs.
            alts = [a for x in lemmas for a in (
                f"exact {x}", f"(apply {x} <;> assumption)", f"(apply {x} <;> simp_all)",
                f"simpa using {x}")]
            if unfold:
                alts.append(f"({unfold}first | " + " | ".join(alts) + ")")
            return "first | " + " | ".join(alts)

        def closes(lemmas: list[str]) -> bool:
            try:
                return fn(node.statement, tactic(lemmas), self.cfg.reuse_probe_heartbeats)
            except Exception as e:
                self.log(f"kb: reuse probe failed: {e}")
                return False

        # One try with all of them; only on a hit, which one it was.
        if not closes(cands):
            return None
        for lemma in cands:
            if closes([lemma]):
                return lemma, f":= by {tactic([lemma])}"
        return None

    def _triviality(
        self, name: str, kind: str, topic: str, statement: str, informal: str,
        meta: dict, override: str, origin: str,
    ) -> str | tuple[str, str, str] | None:
        """Refusal text, a (verdict, detail, proof) to prove it with, or None.

        Only a research statement is probed -- an `original` or `literature`
        theorem not tied to an open problem. A lemma is meant to be easy, and an
        open problem that automation closes is a finding, not a refusal. An
        import is not probed: it comes with its own proof, which is kept.
        """
        prov = (meta.get("provenance") or "").strip()
        fn = getattr(self.env, "trivial_probe", None)
        if (
            not self.cfg.trivial_probe
            or fn is None
            or override.strip()
            or prov not in ("original", "literature")
            or meta.get("open_problem_id")
            or meta.get("lean_from")
        ):
            return None
        try:
            hit = fn(statement, self.cfg.trivial_probe_heartbeats)
        except Exception as e:
            self.log(f"kb: triviality probe failed: {e}")
            return None
        if hit is None:
            return None
        verdict, detail, proof = hit
        if meta.get("refutes"):
            # An easy refutation is the best kind: in, and proved on the spot.
            meta["trivial_probe"] = detail
            return hit
        if verdict == "trivial" and prov == "literature":
            meta["trivial_probe"] = detail
            return hit
        evidence = (
            f"`exact?` proves it with the existing `{detail}` ({proof})"
            if verdict == "duplicate_of"
            else f"{detail} ({proof})"
        )
        self.memory.record_verdict(
            verdict=verdict, evidence=evidence, kind=kind, statement=statement,
            informal=informal, topic=topic, name=name, fingerprint=meta["fingerprint"],
            elab_fp=meta.get("elab_fp", ""),
        )
        self.memory.record_attempt(
            kind="propose", outcome="blocked", name=name, fingerprint=meta["fingerprint"],
            agent=origin, failure_class=verdict, error_excerpt=evidence,
        )
        if verdict == "duplicate_of":
            return (
                f"not a new result: `exact?` closes it with the existing `{detail}`. "
                f"Use `{detail}` instead of restating it."
            )
        return (
            f"not a research statement: {detail}. A statement automation closes on "
            f"its own adds nothing; propose the harder thing this was a step toward."
        )

    def add_refutation(self, node: Node, proof: str = "", explanation: str = "",
                       origin: str = "prover") -> AddResult:
        """State -- and, given a proof, prove -- that `node` is false.

        The negation is built from the node's own signature (`negation_prop`),
        never written by the model, so a proof of it refutes exactly this
        statement. Once it is proved, `accept_proof` records the original as
        disproved; until then the original is only claimed false.
        """
        prefix, prop = negation_prop(node.statement)
        new = f"not_{node.name}"
        i = 2
        while self.store.name_taken(new):
            new, i = f"not_{node.name}_{i}", i + 1
        stmt = f"{prefix}\ntheorem {new} : {prop}" if prefix else f"theorem {new} : {prop}"
        deps = [d.name for d in self.store.direct_deps(node.id) if d.status == "proved"]
        res = self.add_declaration(
            name=new, kind="theorem", topic=node.topic, statement=stmt,
            informal=f"The statement `{node.name}` is false: {explanation.strip() or node.informal}",
            depends_on=deps, depth=node.depth, interest=node.interest, origin=origin,
            meta={"provenance": "original", "source": f"refutes `{node.name}`",
                  "refutes": node.name, "rationale": explanation.strip()},
        )
        if res.ok and res.node is not None and proof.strip():
            fresh = self.store.get(res.node.id) or res.node
            if fresh.status == "proved":
                # The triviality probe already proved it on the way in.
                return AddResult(True, node=fresh)
            if self.accept_proof(fresh, proof):
                return AddResult(True, node=self.store.get(res.node.id))
            return AddResult(False, node=res.node,
                             reason="the refutation is stated but its proof did not verify:\n"
                             + (self.last_rejection or self.verify_proof(res.node, proof).report()))
        return res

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

        Nothing about this is a judgement call: what a declaration uses is a
        fact Lean knows. So the edges are what Lean reports the elaborated
        declaration uses (`_lean_used`). The text alone guessed: once the
        libraries brought root-level names like `F`, `g` and `support`, every
        bound variable `F` and every `p.support` became an edge, and a
        declaration of EconCSLib's `StrategicGame` an edge to ours. The text
        still adds the theorems and instances it names, since those can be
        needed and leave no trace in the term (a `simp` lemma closed by `rfl`,
        a coercion unfolded away), whatever the commands in front of the
        declaration name, and it is all there is when Lean cannot answer.
        """
        text = self._text_used(node, source)
        lean = self._lean_used(node, source)
        if lean is None:
            used = text
        else:
            used = dict(lean)
            for dep in text.values():
                if dep.kind in _TRACELESS_KINDS:
                    used.setdefault(dep.id, dep)
            # What stands before the declaration -- an import's `variable
            # [TotalPreorder U] in`, its notation -- has to elaborate too, and
            # a variable the declaration does not use leaves the term.
            used.update(self._prefix_used(node))
            # A dotted name written out whole is no bound variable, and
            # `unfold`, `delta` or `simp only [...]` can need it and leave no
            # trace: `DefaultCongruence.r`.
            for ident in set(_IDENT.findall(source)):
                if "." in ident and ident != node.name:
                    dep = self._node_of_constant(ident)
                    if dep is not None and self._usable(dep) and dep.id != node.id:
                        used.setdefault(dep.id, dep)
            # `open VNM in` needs a module that declares `VNM`: what the text
            # names inside an opened namespace stays.
            spaces = tuple(f"{ns}." for ns in opened_namespaces(context_prefix(node)))
            if spaces:
                used.update({i: d for i, d in text.items() if d.name.startswith(spaces)})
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

    def _usable(self, dep: Node) -> bool:
        """A node a declaration can import: proved, or queued in this batch --
        the batch builds it first, and what uses it fails with it."""
        return dep.status == "proved" or self.queued(dep.id)

    def _text_used(self, node: Node, source: str) -> dict[str, Node]:
        """Proved nodes the source's text names. A node can be named
        `CatchUpOutcome.neg`, and a proof can reach it as `CatchUpOutcome.neg`,
        as `neg` inside `open CatchUpOutcome`, or as `o.neg` by dot notation --
        the last never spells the name at all. So every dotted identifier
        counts whole and segment by segment, and a dotted node also counts when
        its last component follows a `.`. Over-generous by design: it is the
        fallback when Lean cannot say."""
        used: dict[str, Node] = {}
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
            if dep is not None and self._usable(dep):
                used[dep.id] = dep
        return used

    def _prefix_used(self, node: Node) -> dict[str, Node]:
        """Proved nodes the commands in front of the declaration name. After
        `open EconCSLib in`, or written `EconCSLib.StrategicGame`, the
        `StrategicGame` there is EconCSLib's, not a root-level one of the same
        name. Not what the helper declarations there name: Lean reports what
        those use, and in the text a helper's `let F`, `intro M` or field `V`
        read as our `F`, `M` and `V` (2026-12-22: the refutation of OP-19)."""
        found = self._text_used(node, context_prefix(node, commands_only=True))
        names = {d.name for d in found.values()}
        # `X` that is only the tail of a longer name found here
        # (`EconCSLib.StrategicGame` written out, or under `open EconCSLib`).
        return {i: d for i, d in found.items()
                if not any(n.endswith("." + d.name) for n in names)}

    def _lean_used(self, node: Node, source: str) -> dict[str, Node] | None:
        """Proved nodes the declarations in `source` use, as Lean reports them,
        or None when Lean cannot say."""
        ask = getattr(self.env, "used_constants", None)
        if ask is None:
            return None
        declared = declared_names(source)
        try:
            consts = ask(source, declared)
        except Exception as e:  # a REPL that fails here fails the build later
            self.log(f"kb: could not ask Lean what {node.name} uses: {e}")
            return None
        if consts is None:
            return None
        mine = set(declared) | {node.name}
        used: dict[str, Node] = {}
        for c in set().union(*consts.values()) if consts else ():
            if shared_aux(c):
                continue
            dep = self._node_of_constant(c)
            if dep is not None and dep.name not in mine and self._usable(dep):
                used[dep.id] = dep
        return used

    def _node_of_constant(self, const: str) -> Node | None:
        """The node a constant belongs to: itself, or for what a declaration
        generates (a structure's constructor and fields, `foo.proof_1`,
        `foo.match_1`, `foo.eq_1`) the declaration."""
        dep = self.store.by_name(const)
        if dep is not None:
            return dep
        parts = const.split(".")
        for k in range(len(parts) - 1, 0, -1):
            owner = self.store.by_name(".".join(parts[:k]))
            if owner is None:
                continue
            rest = parts[k:]
            if owner.kind in ("structure", "class", "inductive") or _GENERATED.fullmatch(rest[0]):
                return owner
            return None
        return self._helper_owner(const)

    def _helper_owner(self, const: str) -> Node | None:
        """The node whose helpers declare `const`. A helper -- an instance above
        all -- lives in its owner's module, and the REPL holds it like any
        node, so a statement can lean on it without naming it; the module
        then fails `lake build` with "failed to synthesize instance"."""
        stamp = tuple(self.store.conn.execute(
            "SELECT COUNT(*), COALESCE(MAX(proved_seq), 0) FROM nodes WHERE status='proved'"
        ).fetchone())
        cached = getattr(self, "_helper_index", None)
        if cached is None or cached[0] != stamp:
            index: dict[str, str] = {}
            for node in self.store.nodes(status="proved"):
                for name in declared_names((node.meta or {}).get("helpers") or ""):
                    index.setdefault(name, node.id)
            cached = self._helper_index = (stamp, index)
        owner = cached[1].get(const)
        if owner:
            return self.store.get(owner)
        # The REPL also sees helpers of earlier modules awaiting this build.
        # Keep these out of the proved index as the queue changes independently.
        return next((q.node for q in self._queued or [] if const in q.helper_names), None)

    # -------------------------------------------------------------- proving
    def verify_proof(self, node: Node, proof: str, helpers: str = "") -> CheckResult:
        """Elaborate a candidate proof against the current environment."""
        context = helpers.strip() or (node.meta.get("helpers") or "")
        context = name_anonymous_local_instances(context, node.name)
        return self.check_source(node.statement, proof, context)

    @staticmethod
    def proof_helpers(node: Node, helpers: str = "") -> str:
        """Stored definitions remain part of the target when a prover adds lemmas."""
        return prepend_helpers(helpers, node.meta.get("helpers") or "")

    def _elaborate_candidate(self, source: str, *, check_axioms: Sequence[str],
                             **options) -> CheckResult:
        """Check module-local helpers against a REPL shared by several modules."""
        check = self.env.elaborate(source, check_axioms=check_axioms, **options)
        candidate = source
        collisions: set[str] = set()
        aliases: dict[str, str] = {}
        while not check.ok:
            new = private_name_collisions(d.text for d in check.errors) - collisions
            if not new:
                break
            collisions.update(new)
            revised = rename_replay_private_names(source, collisions, source)
            if revised == candidate:
                break
            candidate = revised
            aliases = dict(zip(declared_names(source), declared_names(candidate), strict=True))
            names = [aliases.get(name, name) for name in check_axioms]
            check = self.env.elaborate(candidate, check_axioms=names, **options)
        for original, actual in aliases.items():
            if actual != original:
                for reports in (check.axioms, check.untrusted):
                    if actual in reports:
                        reports[original] = reports[actual]
        return check

    def check_source(
        self, statement: str, proof: str, helpers: str = "", timeout: int | None = None
    ) -> CheckResult:
        """Elaborate a statement with its proof and helpers, checking the axioms
        of everything it declares. Nothing is stored."""
        source = proof_source(statement, proof, helpers)
        return self._elaborate_candidate(source, check_axioms=declared_names(source), timeout=timeout)

    def accept_proof(
        self,
        node: Node,
        proof: str,
        helpers: str = "",
        check: CheckResult | None = None,
    ) -> bool:
        self.last_proof_retained = False
        self.last_rejection = ""
        check = check or self.verify_proof(node, proof, helpers)
        if not check.verified:
            self.last_rejection = check.report()
            return False
        # From the check below until the store says proved (or not), this node
        # is ours alone: two accepts at once -- a lane's prover and the reuse
        # sweep, or an `aftd add` batch -- left the module with one proof and
        # the store with the other (3 nodes, 11-01..11-05), or a failed one
        # removed the module the other had just built.
        release = self._lock_node(node)
        if release is None:
            self.last_rejection = (f"another worker is accepting a proof of {node.name}; "
                                   f"not accepted here")
            self.log(f"kb: {self.last_rejection}")
            return False
        try:
            ok, queued = self._accept_locked(node, proof, helpers, check, release)
        except BaseException:
            release()
            raise
        if not queued:
            release()
        return ok

    INTERRUPTED_BATCH = "the run stopped before its batch was built"

    @classmethod
    def definition_pending(cls, node: Node) -> bool:
        # Older interrupted batches marked even unbuilt definitions rejected.
        return node.status == "proposed" or (
            node.status == "rejected" and node.last_error == cls.INTERRUPTED_BATCH
        )

    def _gate_definition(self, node: Node) -> str | None:
        """Build a definition's module, or queue it in a batch; the failure, or
        None. It holds the node's lock until settled, so a `proposed` one whose
        lock is free belongs to a process that died (`resume_definition`)."""
        release = self._lock_node(node)
        if release is None:
            return f"another process is building {node.name}"
        current = self.store.get(node.id)
        if current is None or not self.definition_pending(current):
            release()  # settled while we waited for the lock
            return None if current is not None and current.status == "proved" else (
                f"{node.name} was rejected meanwhile")

        def passed() -> None:
            try:
                self.store.update(node.id, status="proved", last_error="")
                self.env.regenerate_root([n.name for n in self.store.nodes(status="proved")])
            finally:
                release()

        def failed(why: str) -> None:
            try:
                if node.meta.get("lean_from"):
                    # Someone else's definition that does not build here
                    # leaves no trace, like an imported proof that does not
                    # compile: its name is not retired, and a fixed import
                    # can bring it in.
                    self.store.remove_node(node.id)
                elif why == self.INTERRUPTED_BATCH:
                    self.store.update(node.id, status="proposed", last_error=why)
                else:
                    self.store.update(node.id, status="rejected", last_error=why)
            finally:
                release()

        try:
            if current.status == "rejected":
                self.store.update(node.id, status="proposed")
            return self._gate(node, passed, failed)
        except BaseException:
            release()
            raise

    def resume_definition(self, node: Node) -> str | None:
        """Check and build again a definition left `proposed` by a process that
        died before its batch was built; the failure, or None. Adding it again
        did nothing, and all that used it stayed blocked (2026-12-16, OP-3800)."""
        if self.queued(node.id):
            return None
        source = node.source()
        check = self._elaborate_candidate(source, check_axioms=[node.name])
        if not check.verified:
            return "definition is not axiom-clean:\n" + check.report()
        self._record_used_nodes(node, source)
        return self._gate_definition(self.store.get(node.id) or node)

    def _lock_node(self, node: Node) -> Callable[[], None] | None:
        """Take `node`'s accept lock (a file lock: shared with other
        processes, and between threads, each opening its own); a release
        function, or None if it stays held past `accept_lock_wait_s`."""
        if self.queued(node.id):
            # Held by this knowledge base's own batch, released only by its
            # flush: waiting here would wait for ourselves.
            return None
        d = self.env.root / ".lake" / "aftd-accept"
        d.mkdir(parents=True, exist_ok=True)
        fh = open(d / f"{node.id}.lock", "a")
        end = time.time() + self.cfg.accept_lock_wait_s
        while True:
            try:
                fcntl.flock(fh, fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except BlockingIOError:
                if time.time() >= end:
                    fh.close()
                    return None
                time.sleep(0.5)
        done = []

        def release() -> None:
            if not done:
                done.append(True)
                try:
                    fcntl.flock(fh, fcntl.LOCK_UN)
                finally:
                    fh.close()

        return release

    def _accept_locked(self, node: Node, proof: str, helpers: str, check: CheckResult,
                       release: Callable[[], None]) -> tuple[bool, bool]:
        """`accept_proof` holding the node's lock: (accepted, queued). Queued:
        in a batch, `release` runs once `flush_offline` has settled it."""

        def proved_meanwhile() -> bool:
            current = self.store.get(node.id)
            if node.status != "proved" and current is not None and current.status == "proved":
                self.last_proof_retained = True
                self.log(f"kb: {node.name} was proved meanwhile; kept its accepted proof")
                return True
            return False

        # Loading Lean and checking dependencies can take long enough for
        # another worker to finish this node. Do not put its accepted proof
        # back in a batch, where an abandoned build could remove its module.
        if proved_meanwhile():
            return True, False
        proof = proof.strip()
        if not proof.startswith((":=", "where", "|")):
            proof = ":= " + proof
        meta = dict(node.meta)
        if helpers.strip():
            meta["helpers"] = helpers.strip()
        proof_meta = {}
        if helpers.strip():
            proof_meta["helpers"] = helpers.strip()
        if meta.get("lean_from"):
            proof_meta["lean_from"] = meta["lean_from"]
        # Nothing is written as proved until the offline build has passed. It
        # used to be marked proved first and retracted on failure, so for the
        # length of `lake build` -- and for good if anything between the two
        # writes raised -- an unchecked proof stood in the store as proved.
        current = self.store.get(node.id) or node
        candidate = replace(current, proof=proof, meta={**current.meta, **proof_meta})
        # Before building: the module's imports are generated from the edges,
        # so they have to be right first.
        added = self._record_used_nodes(candidate, candidate.source())
        if added:
            self.log(
                f"kb: {node.name} also uses {', '.join(added)}; recorded the edge(s)"
            )
        if proved_meanwhile():
            return True, False
        before = candidate.status

        def passed() -> None:
            # Metadata can change while Lean checks or builds this proof. Keep
            # those changes and only add fields belonging to this proof.
            self.store.update(
                node.id,
                proof=proof,
                status="proved",
                last_error="",
                axioms=", ".join(sorted({a for v in check.axioms.values() for a in v})),
                meta_patch=proof_meta,
            )
            settled = self.store.get(node.id)
            if settled and any(settled.meta.get(k) != candidate.meta.get(k)
                               for k in ("provenance", "source")):
                from . import provenance
                provenance.restamp(self.env.node_path(node.name), settled.meta)
            self.env.regenerate_root([n.name for n in self.store.nodes(status="proved")])
            self.store.log(
                "kb",
                "node_proved",
                node.id,
                name=node.name,
                elapsed=check.elapsed,
                axioms=check.axioms,
            )
            self._drop_unused_lemmas(node)
            proved = self.store.get(node.id) or node
            for fp in {proved.meta.get("fingerprint"), proved.meta.get("retry_of")} - {None, ""}:
                if self.memory.get(fp) is not None:
                    self.memory.settle(fp)
            if proved.meta.get("refutes"):
                self._disproved(proved)
            elif proved.meta.get("open_problem_role") == "negation":
                self._negates_problem(proved)

        def failed(why: str) -> None:
            self.store.update(node.id, status=before, last_error=why)
            self.store.log("kb", "offline_rejected", node.id, name=node.name)
            self.last_rejection = why

        def passed_then_release() -> None:
            try:
                passed()
            finally:
                release()

        def failed_then_release(why: str) -> None:
            try:
                failed(why)
            finally:
                release()

        if self._gate(candidate, passed_then_release, failed_then_release) is not None:
            return False, False  # settled now: failed() released the lock
        if self.queued(node.id):
            # Out of the provers' queue until its batch is built; the lock is
            # held until `flush_offline` (or `abandon_offline`) settles it.
            self.store.update(node.id, status="proposed")
            return True, True
        return True, False

    def _drop_unused_lemmas(self, node: Node) -> None:
        """The lemmas `node` was split into that its module does not import:
        proved without them (Claude Code did so with
        subgroup_rigidity_order_of_mds), the edge says a verified declaration
        rests on an unproved one, and the site refuses that."""
        try:
            text = self.env.node_path(node.name).read_text()
        except (AttributeError, OSError):
            return
        imported = set(re.findall(r"^import (\S+)", text, re.M))
        rows = self.store.conn.execute(
            "SELECT e.src, n.name FROM edges e JOIN nodes n ON n.id=e.src "
            "WHERE e.dst=? AND e.kind='lemma_of' AND n.status<>'proved'", (node.id,)).fetchall()
        stale = [(src, name) for src, name in rows if self.env.node_module(name) not in imported]
        if not stale:
            return
        with self.store.tx() as c:
            c.executemany("DELETE FROM edges WHERE src=? AND dst=?",
                          [(src, node.id) for src, _ in stale])
        self.log(f"kb: {node.name} was proved without {', '.join(n for _, n in stale)}; "
                 "dropped the lemma edge(s)")

    def _disproved(self, refutation: Node) -> None:
        """`refutation` proves another node's negation: that node is false, in Lean."""
        target = self.store.by_name(refutation.meta["refutes"])
        if target is None:
            return
        self._mark_disproved(target, refutation)

    def _negates_problem(self, refutation: Node) -> None:
        """`refutation` is a list entry's `negation`, proved: the entry's own
        `statement` theorems are false, so they leave the provers' queue.

        Linked by role rather than named in `refutes`: Claude Code states a
        refutation against the entry, and the false statement can sit beside
        it in the queue for days otherwise.
        """
        from .open_problems import SETTLING_KINDS, OpenProblems

        entry = OpenProblems(self.store).get(refutation.meta.get("open_problem_id") or 0)
        for link in entry.links if entry else []:
            target = self.store.by_name(link.get("node", ""))
            if (link.get("role") == "statement" and target is not None
                    and target.kind in SETTLING_KINDS and target.id != refutation.id):
                self._mark_disproved(target, refutation)

    def _mark_disproved(self, target: Node, refutation: Node) -> None:
        why = f"its negation is proved in Lean as `{refutation.name}`"
        self.memory.record_verdict(verdict="disproved", evidence=why, node=target,
                                   fingerprint=target.meta.get("retry_of") or "")
        if target.status in ("proved", "rejected"):
            return
        if target.meta.get("open_problem"):
            # Not "needs help": settled, the other way. Out of the queue.
            meta = dict(target.meta)
            meta["parked"] = True
            meta["disproved_by"] = refutation.name
            self.store.update(target.id, status="stuck", last_error=why, meta=meta)
            self.store.log("kb", "node_disproved", target.id, name=target.name, by=refutation.name)
        else:
            self.reject(target, why, agent="kb", verdict="")

    def offline_check(self, node: Node) -> str | None:
        """Build the node's module with `lake build`; the failure report, or None."""
        if not self.cfg.offline_gate:
            return None
        ok, output = self.env.lake_build_batched(
            self.env.node_module(node.name), timeout=self.cfg.offline_gate_timeout
        )
        return None if ok else self._offline_report(output)

    @staticmethod
    def _offline_report(output: str) -> str:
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

    def _module_deps(self, node: Node) -> list[str]:
        """The dependencies `node`'s module imports: those that have a module.

        A decomposition leaves edges to lemmas it asked for, and a proof found
        without one of them must not import it: an unproved node is not built,
        so the import alone fails `lake build`. What a proof actually uses was
        added as an edge, and it is proved -- or queued in the same batch.
        """
        return [d.name for d in self.store.direct_deps(node.id)
                if d.status == "proved" or self.queued(d.id)]

    def _offline_gate(self, node: Node) -> str | None:
        """Write `node`'s module and build it offline; the failure report, or None.

        Unless the build passes, the module is removed again, and an exception
        on the way counts as a failure: the caller marks the node proved only on
        None. The root import list is left alone, since only proved nodes are in
        it.
        """
        deps = self._module_deps(node)
        try:
            self.env.write_node_file(node, deps)
            offline = self.offline_check(node)
        except Exception as e:
            offline = f"OFFLINE BUILD DID NOT RUN, so this is not a proof: {type(e).__name__}: {e}"
        if offline is not None:
            try:
                self.env.remove_node_file(node.name)
            except OSError as e:
                self.log(f"kb: could not remove the module of {node.name}: {e}")
        return offline

    def _gate(
        self, node: Node, passed: Callable[[], None], failed: Callable[[str], None]
    ) -> str | None:
        """Build `node`'s module, then call `passed()` or `failed(why)`; the
        failure report, or None.

        In a batch (`defer_offline`) the module is only written, and
        `flush_offline` calls one of the two once the batch is built.
        """
        if self._queued is None:
            offline = self._offline_gate(node)
            if offline is None:
                passed()
            else:
                failed(offline)
            return offline
        deps = self._module_deps(node)
        try:
            self.env.write_node_file(node, deps)
        except Exception as e:
            why = f"OFFLINE BUILD DID NOT RUN, so this is not a proof: {type(e).__name__}: {e}"
            self._drop_module(node.name)
            failed(why)
            return why
        self._queued.append(Queued(node, passed, failed))
        return None

    def defer_offline(self) -> None:
        """Build modules in batches from now on: an accepted node waits, out of
        the provers' queue, until `flush_offline` builds its module.

        Every fresh `lean` process here waits minutes for the endpoint scanner
        to pass Mathlib's files, and in one `lake build` only the first one
        does, so a batch costs about what one module did.
        """
        if self.cfg.offline_gate and self._queued is None:
            self._queued = []

    def queued(self, node_id: str) -> bool:
        return any(q.node.id == node_id for q in self._queued or [])

    @property
    def n_queued(self) -> int:
        return len(self._queued or [])

    def flush_offline(self, after: Callable[[Node, str | None], None] | None = None
                      ) -> list[tuple[Node, str | None]]:
        """Build every queued module in one `lake build`, and settle each node:
        proved if its module built, as before (or gone) if it did not.

        Returns (node, failure report or None): what built in the order it was
        queued, then what failed in the reverse order. A failed import is
        removed, and a node cannot be removed while something depends on it;
        whatever in the batch depends on a failed node failed with it and was
        queued after it, so dependents go first. `after` runs on each node as
        soon as it is settled, before the next: what the caller does with a
        failure (removing an imported theorem) must happen before the
        definition it uses is removed.
        """
        batch = list(self._queued or [])
        if not batch:
            return []
        mods = [self.env.node_module(q.node.name) for q in batch]
        # Read now: a failed import is removed with its edges.
        deps = {q.node.id: {d.name for d in self.store.direct_deps(q.node.id)} for q in batch}
        names = {q.node.name: m for q, m in zip(batch, mods)}
        uses = {m: {names[d] for d in deps[q.node.id] if d in names} for q, m in zip(batch, mods)}
        built, output = self._build_batch(mods, uses)
        self._queued = []
        passed: list[tuple[Queued, None]] = []
        failures: list[tuple[Queued, str]] = []
        failed: set[str] = set()
        for q, m in zip(batch, mods):
            if m not in built:
                why = self._offline_report(self._lines_about(m, output) or output)
            elif deps[q.node.id] & failed:
                # Cannot happen when Lean is right (it imports the failed
                # module); if it does, it goes with what it was built on.
                why = "OFFLINE BUILD REJECTED: a module it imports did not build."
            else:
                passed.append((q, None))
                continue
            failed.add(q.node.name)
            failures.append((q, why))
        for q, _ in passed:
            q.passed()
            if after:
                after(q.node, None)
        for q, why in reversed(failures):
            self._drop_module(q.node.name)
            q.failed(why)
            if after:
                after(q.node, why)
        return [(q.node, why) for q, why in passed + failures[::-1]]

    def abandon_offline(self, why: str, after: Callable[[Node, str | None], None] | None = None
                        ) -> list[tuple[Node, str]]:
        """Settle every queued node as failed, building nothing (the run stops).
        Dependents first, each one done with before the next, as in
        `flush_offline`."""
        batch, self._queued = list(self._queued or []), ([] if self._queued is not None else None)
        for q in reversed(batch):
            self._drop_module(q.node.name)
            q.failed(why)
            if after:
                after(q.node, why)
        return [(q.node, why) for q in reversed(batch)]

    def _build_batch(self, mods: list[str], uses: dict[str, set[str]] | None = None
                     ) -> tuple[set[str], str]:
        """`lake build` the modules together; those that built, and the output.
        `uses`: for each module, the modules of the batch it imports."""
        timeout = max(self.cfg.offline_gate_timeout, self.cfg.lake_build_timeout)
        for m in mods:
            # So that an `.olean` afterwards is one this build wrote: Lean writes
            # none for a module with an error.
            self.env.clear_build(m)
        try:
            ok, output = self.env.lake_build(mods, timeout=timeout)
        except Exception as e:
            ok, output = False, f"OFFLINE BUILD DID NOT RUN: {type(e).__name__}: {e}"
        if ok:
            return set(mods), output
        # Lake stops at the first module that fails, and what it never reached
        # has no `.olean` either. Without the modules the output names and
        # what imports them, the rest is asked again.
        # Each round drops at least one module, so this ends; a batch with
        # many bad modules needs many rounds, each far cheaper than building
        # the batch one module at a time.
        rest, log = list(mods), output
        for _ in range(len(mods)):
            # Named and without an `.olean`: a module named only for its
            # warnings did build.
            bad = {m for m in rest if self._lines_about(m, log) and not self.env.built(m)}
            if not bad:
                break
            while True:
                more = {m for m in rest if m not in bad and (uses or {}).get(m, set()) & bad}
                if not more:
                    break
                bad |= more
            rest = [m for m in rest if m not in bad]
            if not rest:
                break
            try:
                ok, log = self.env.lake_build(rest, timeout=timeout)
            except Exception:
                break
            output += "\n" + log
            if ok:
                return set(rest), output
        have = [m for m in rest if self.env.built(m)]
        if have:
            # Asked again for just those: nothing to build if they did, and a
            # pass is `lake build` itself saying so.
            try:
                again, _ = self.env.lake_build(have, timeout=timeout)
            except Exception:
                again = False
            if again:
                return set(have), output
        # Could not tell which built: one at a time, dependencies first, and
        # not those the output already named.
        built = set()
        for m in rest:
            try:
                one, text = self.env.lake_build([m], timeout=self.cfg.offline_gate_timeout)
            except Exception as e:
                one, text = False, f"{type(e).__name__}: {e}"
            if one:
                built.add(m)
            else:
                output += "\n" + text
        return built, output

    @staticmethod
    def _lines_about(module: str, output: str) -> str:
        path = module.replace(".", "/") + ".lean"
        return "\n".join(l for l in output.splitlines() if path in l or module in l)

    def _drop_module(self, name: str) -> None:
        try:
            self.env.remove_node_file(name)
        except OSError as e:
            self.log(f"kb: could not remove the module of {name}: {e}")

    def materialise(self, node: Node) -> None:
        """Write the node's Lean module and refresh the project root import list."""
        deps = self._module_deps(node)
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
        owner = self.store.module_owner(new_name)
        if owner and owner != node.name:
            return AddResult(False, reason=f"'{new_name}' would share the Lean module of '{owner}'")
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
            source = probe.source()
            checked_name = new_name
            if node.meta.get("helpers"):
                # The committed REPL already contains the old declaration's
                # private helpers. Re-elaborating them at the same scope would
                # collide with those names even though the new module is valid.
                scope = f"AFTDRenameProbe_{node.id}"
                source = f"namespace {scope}\n{source}\nend {scope}"
                checked_name = f"{scope}.{new_name}"
            check = self.env.elaborate(source, check_axioms=[checked_name])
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
        fresh = self.store.get(node.id)
        assert fresh is not None
        if fresh.status == "proved":
            # The renamed module must build offline like any other proof. Only
            # its own module is built, so the old one can stay until it passes.
            offline = self._offline_gate(fresh)
            if offline is not None:
                self.store.update(
                    node.id,
                    name=old_name,
                    statement=node.statement,
                    proof=node.proof,
                    informal=node.informal,
                    doc=node.doc,
                    meta=dict(node.meta),
                )
                if module_suffix(old_name) == module_suffix(new_name):
                    # Same file: the failed build overwrote and then removed it.
                    self.materialise(self.store.get(node.id) or node)
                return AddResult(False, reason="renamed module " + offline)
            # Then the old module goes, or `lake build` compiles both and the
            # root import list keeps a file nothing produces.
            if module_suffix(old_name) != module_suffix(new_name):
                self.env.remove_node_file(old_name)
            self.env.regenerate_root(
                [n.name for n in self.store.nodes(status="proved")]
            )
        else:
            self.env.remove_node_file(old_name)
            self.env.regenerate_root(
                [n.name for n in self.store.nodes(status="proved")]
            )
        self.store.log(
            agent, "node_renamed", node.id, old=old_name, new=new_name, reason=reason
        )
        return AddResult(True, node=fresh)

    # ------------------------------------------------------------- retiring
    def reject(
        self, node: Node, reason: str, agent: str = "manager", verdict: str | None = None
    ) -> bool:
        """Retire a node. Returns False when it was parked instead.

        What the retirement says about the statement is remembered against its
        fingerprint (`verdict`, read off `reason` when not given; '' records
        nothing), so the same statement under another name is caught on the
        way back in.

        An open problem is not wrong for being out of reach: retiring it as
        `rejected` would tell the site's readers the statement was refused. It
        is parked as `stuck` -- "needs help" -- and leaves the prove queue until
        someone unparks it.

        A node whose proof is being accepted is not retired (False): the
        accept would mark it proved after its module was removed here, and the
        root would import a module that does not exist (2026-12-09).
        """
        release = self._lock_node(node)
        if release is None:
            self.log(f"kb: a proof of {node.name} is being accepted; not retired")
            return False
        try:
            return self._reject_locked(node, reason, agent, verdict)
        finally:
            release()

    def _reject_locked(self, node: Node, reason: str, agent: str, verdict: str | None) -> bool:
        """`reject` holding the node's accept lock."""
        verdict = classify_reason(reason) if verdict is None else verdict
        # A statement that is wrong as stated (vacuous, disproved, a duplicate)
        # is retired though it is an open problem's: only reach is no verdict.
        if node.meta.get("open_problem") and verdict not in FINAL:
            meta = dict(node.meta)
            meta["parked"] = True
            meta["parked_at"] = time.time()
            self.store.update(node.id, status="stuck", last_error=reason, meta=meta)
            self.store.log(agent, "node_parked", node.id, name=node.name, reason=reason)
            self.memory.record_attempt(kind="retire", outcome="parked", node=node,
                                       agent=agent, error_excerpt=reason)
            return False
        self.store.update(node.id, status="rejected", last_error=reason)
        self.env.remove_node_file(node.name)
        self.env.regenerate_root([n.name for n in self.store.nodes(status="proved")])
        self.store.log(agent, "node_rejected", node.id, name=node.name, reason=reason)
        self.memory.record_attempt(kind="retire", outcome="rejected", node=node, agent=agent,
                                   failure_class=verdict, error_excerpt=reason)
        if verdict:
            strength = "claude" if node.meta.get("assigned_prover") == "claude" else "agents"
            self.memory.record_verdict(verdict=verdict, evidence=reason, node=node,
                                       fingerprint=node.meta.get("retry_of") or "",
                                       strength=strength)
        return True

    # -------------------------------------------------------------- context
    def prover_context(self, node: Node) -> str:
        """The bounded context a prover sees.

        Direct dependencies contribute their *signature only* -- never their
        proofs. This is what keeps the prompt size flat as the knowledge base
        grows from ten theorems to a thousand.
        """
        parts: list[str] = []
        if node.meta.get("helpers"):
            parts.append("### Local Lean context stored with this target")
            parts.append(
                "These definitions and commands are part of the target, not missing "
                "global declarations. The target's Lean tools and proof submission "
                "prepend them automatically; submit only additional helper lemmas. "
                "Separately stored lemmas still need their own declared dependencies."
            )
            parts.append(f"```lean\n{node.meta['helpers'].strip()}\n```")
        if node.meta.get("open_problem"):
            parts.append(OPEN_PROBLEM_NOTE)
        deps = self.store.direct_deps(node.id)
        if deps:
            parts.append(
                "### Declarations this node depends on (already proved, in scope)"
            )
            for d in deps[: self.cfg.max_dep_signatures]:
                parts.append(f"-- {d.informal.strip()}" if d.informal else "")
                if d.status != "proved":
                    # Normally `ready_to_prove` holds the node until its deps are
                    # proved; a forced attempt must not be told otherwise, or it
                    # builds on a module the offline build does not have.
                    parts.append(f"-- NOT PROVED YET ({d.status}): not built, do not use it")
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
        history = self.memory.history_text(node)
        if history:
            parts.append(history)
        recalled = self.memory.prefetched_recall(node)
        if recalled:
            parts.append(recalled)
        if node.last_error and node.last_error[:200] not in history:
            parts.append("### What went wrong on the previous attempt")
            parts.append(node.last_error[:3000])
        return "\n".join(parts)
