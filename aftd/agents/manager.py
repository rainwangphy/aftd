"""The Manager: owns the dependency graph.

It is invoked in three modes by the scheduler -- decompose a stuck node, triage a
batch of new statements, or set the direction for the next round. All three use
the same tool set; only the task prompt differs.
"""

from __future__ import annotations

from typing import Any, Sequence

from ..kb import KnowledgeBase, Node
from ..search import Corpus, Retrieval
from .base import Agent, AgentRun, Tool, ToolOutcome
from .prompts import MANAGER_SYSTEM
from .tools import (
    check_statement_tool,
    lean_check_tool,
    literature_tools,
    memory_ask_tools,
    memory_search_tool,
    retrieval_tools,
)

# What a rejection says about the statement, as memory records it. `misnamed`
# records nothing: the statement is fine under an honest name.
_VERDICTS = {
    "duplicate": "duplicate_of",
    "trivial": "trivial",
    "vacuous": "vacuous",
    "ill_formed": "ill_formed",
    "false": "false_claimed",
    "out_of_reach": "out_of_reach",
    "unfaithful": "rejected",
    "not_worth": "rejected",
    "misnamed": "",
}

_STR = {"type": "string"}


def _triage_entry(n: Node, memory=None) -> str:
    """One node as the Manager sees it, round-trip evidence included.

    The blind read-back is the most informative line here: it is what the Lean
    says to someone who was not told what it was meant to say. A `mismatch` node
    should not exist -- the gate drops those -- so anything other than
    `faithful` is a flag, and `error` means the check never ran at all.
    """
    rt = n.meta.get("roundtrip") or {}
    lines = [
        f"- `{n.name}` [{n.kind}, {n.topic}, interest {n.interest}, "
        f"difficulty {n.meta.get('difficulty','?')}]",
        f"  {n.informal.strip()}",
        f"  {n.meta.get('provenance') or 'unstated'}"
        f" -- source: {n.meta.get('source') or '(none cited)'}",
    ]
    if n.meta.get("rationale"):
        lines.append(f"  why it was proposed: {n.meta['rationale']}")
    if n.meta.get("axis"):
        lines.append(
            f"  a variation of `{n.meta.get('baseline')}` along {n.meta['axis']}: "
            f"{n.meta.get('delta', '')}"
            + (f" [Lean: {n.meta['axis_check']}]" if n.meta.get("axis_check") else "")
        )
    rv = n.meta.get("review")
    if rv:
        lines.append(
            f"  referee: NOT SCORED ({rv['error']})" if rv.get("error") else
            f"  referee: {rv.get('score')} {rv.get('scores', {})} -- {rv.get('comment', '')}"
            + (f" [axis should be {rv.get('axis_better') or 'different'}]"
               if rv.get("axis_ok") is False else "")
        )
    if n.meta.get("prior_art"):
        lines.append(f"  claims no prior art, having searched: {n.meta['prior_art']}")
    if rt:
        lines.append(
            f"  round-trip: English {rt.get('verdict','?')}"
            + (" VACUOUS" if rt.get("vacuous") else "")
            + f", Lean {rt.get('lean_verdict','?')}"
            + (" (the English is ambiguous)" if rt.get("english_ambiguous") else "")
        )
        if rt.get("reading"):
            lines.append(f"  read back from the Lean: {str(rt['reading']).strip()}")
        for issue in rt.get("issues") or []:
            lines.append(f"    - {issue}")
        if rt.get("formalization"):
            lines.append(
                "  formalized independently from the English: "
                + str(rt["formalization"]).strip().replace("\n", " ")
            )
        for issue in rt.get("lean_issues") or []:
            lines.append(f"    - {issue}")
        if rt.get("lean_probe"):
            lines.append(f"    Lean's probe: {rt['lean_probe']}")
    lines.append(f"  ```lean\n  {n.statement.strip()}\n  ```")
    if n.meta.get("retry_of"):
        lines.append(f"  a RETRY of a statement memory had refused: {n.meta.get('retry_reason', '')}")
    if memory is not None:
        near = memory.near(f"{n.informal} {n.statement}", topic=n.topic)
        if near:
            lines.append("  close to statements that already failed here:")
            for sim, row in near:
                lines.append(
                    f"    - {'/'.join(row['names'][:2]) or row['fingerprint']} "
                    f"[{row['verdict']}, overlap {sim:.0%}]: {row['informal'][:160]}"
                    f" -- {row['evidence'][:200]}"
                )
            lines.append("    If it is really one of these again, reject it with that verdict; "
                         "if it differs, the difference should be visible in its rationale.")
    return "\n".join(lines)


OPEN_DECOMPOSE = """\
**This node is an open problem, flagged by the maintainers.** Being open is why
it is here, not a reason to retire it: do not reject it or send it back
unchanged. Add a ladder of partial results that Lean can settle now and that a
proof of the target would plausibly use -- structural lemmas about the
definitions, small instances (via a computable mirror and kernel `decide`),
special cases, the provable half of a characterisation, a strengthened
invariant for general positions. Each lemma `blocks` this node. A piece that
is itself still open -- one half of an equivalence, a sharper sub-conjecture
-- gets `open_problem: true`; a routine lemma does not. When the
decomposition budget is spent the node is parked as "needs help" automatically.
"""


class Manager(Agent):
    name = "manager"

    def __init__(
        self,
        cfg,
        spec,
        llm,
        store,
        kb: KnowledgeBase,
        retrieval: Retrieval,
        log=None,
        corpus: Corpus | None = None,
    ):
        super().__init__(cfg, spec, llm, store, log)
        self.kb = kb
        self.retrieval = retrieval
        self.corpus = corpus or Corpus(cfg.papers_dir)
        self._parent: Node | None = None
        self._default_topic: str = ""
        self._added: list[str] = []

    def system_prompt(self) -> str:
        return MANAGER_SYSTEM

    def tools(self) -> list[Tool]:
        helpers = (self._parent.meta.get("helpers") or "") if self._parent else ""
        return [
            *retrieval_tools(self.retrieval),
            # Read-only: triage is where a statement's fidelity to the field is
            # judged, and that needs the sources. Filling the corpus is the
            # Proposer's job, not a side effect of reviewing.
            *literature_tools(self.corpus, allow_fetch=False),
            lean_check_tool(self.kb.env, helpers),
            check_statement_tool(self.kb.env, helpers),
            memory_search_tool(self.kb.memory),
            *memory_ask_tools(self, topic=self._default_topic),
            Tool(
                "add_lemma",
                "Add a node to the graph. `blocks` lists nodes that should now depend "
                "on it (they will not be attempted until this is proved). The "
                "statement is type-checked before insertion.",
                {
                    "type": "object",
                    "properties": {
                        "name": _STR,
                        "kind": {
                            "type": "string",
                            "enum": [
                                "theorem",
                                "def",
                                "abbrev",
                                "instance",
                                "structure",
                                "class",
                                "inductive",
                            ],
                        },
                        "topic": _STR,
                        "informal": _STR,
                        "doc": _STR,
                        "statement": {**_STR, "description": "Lean signature, no `:=`"},
                        "body": {**_STR, "description": "definitions only"},
                        "depends_on": {"type": "array", "items": _STR},
                        "blocks": {
                            "type": "array",
                            "items": _STR,
                            "description": "nodes that will depend on this lemma",
                        },
                        "plan": {
                            **_STR,
                            "description": "proof hint passed to the Prover",
                        },
                        "open_problem": {
                            "type": "boolean",
                            "description": (
                                "only when splitting an open problem: true if this "
                                "piece is itself open (as hard as a half of the parent, "
                                "say), so it is parked rather than rejected when out of reach"
                            ),
                        },
                    },
                    "required": ["name", "kind", "informal", "statement"],
                },
                self._add_lemma,
            ),
            Tool(
                "rename_node",
                "Correct a node's name when it promises more than the statement "
                "delivers. The declaration is re-verified in Lean under the new "
                "name before anything is committed; supply `statement` and "
                "`proof` as well to rename misleading binders at the same time. "
                "Refused for nodes something else depends on.",
                {
                    "type": "object",
                    "properties": {
                        "name": _STR,
                        "new_name": _STR,
                        "statement": {
                            **_STR,
                            "description": "optional replacement signature",
                        },
                        "proof": {**_STR, "description": "optional replacement proof"},
                        "informal": {
                            **_STR,
                            "description": "optional replacement English statement",
                        },
                        "doc": {
                            **_STR,
                            "description": "optional replacement docstring -- rewrite "
                            "it whenever it repeats the claim the name was making",
                        },
                        "reason": {**_STR, "description": "why the old name was wrong"},
                    },
                    "required": ["name", "new_name", "reason"],
                },
                self._rename,
            ),
            Tool(
                "link_dependency",
                "Add a dependency edge: `dependency` must be proved before `dependent`.",
                {
                    "type": "object",
                    "properties": {"dependency": _STR, "dependent": _STR},
                    "required": ["dependency", "dependent"],
                },
                self._link,
            ),
            Tool(
                "set_node_status",
                "Retire a node (`rejected`) or return it to the prove queue "
                "(`stated`, which also clears its attempt counter).",
                {
                    "type": "object",
                    "properties": {
                        "name": _STR,
                        "status": {"type": "string", "enum": ["rejected", "stated"]},
                        "reason": _STR,
                        "verdict": {
                            "type": "string",
                            "enum": list(_VERDICTS),
                            "description": "with `rejected`: what is wrong with the "
                            "statement itself. It is remembered against the "
                            "statement (not the name), so the same claim under "
                            "another name is refused later -- `misnamed` records "
                            "nothing, since the statement is fine under an honest "
                            "name (prefer `rename_node` for that)",
                        },
                        "duplicate_of": {
                            **_STR,
                            "description": "with verdict `duplicate`: the node or "
                            "Mathlib declaration it duplicates",
                        },
                    },
                    "required": ["name", "status", "reason"],
                },
                self._set_status,
            ),
            Tool(
                "submit_decision",
                "Finish this task: summarise what you changed and, optionally, which "
                "topic the Proposer should work on next.",
                {
                    "type": "object",
                    "properties": {
                        "summary": _STR,
                        "focus_topic": {
                            **_STR,
                            "description": "topic name for the next round",
                        },
                        "guidance": {
                            **_STR,
                            "description": "one paragraph of direction for the "
                            "Proposer",
                        },
                        "outcome": {
                            "type": "string",
                            "enum": ["decomposed", "triaged", "directed", "no_action"],
                        },
                    },
                    "required": ["summary", "outcome"],
                },
                self._submit,
            ),
        ]

    # ----------------------------------------------------------------- tools
    def _add_lemma(self, a: dict) -> ToolOutcome:
        parent = self._parent
        depth = (parent.depth + 1) if parent else 0
        if depth > self.cfg.max_depth:
            return ToolOutcome(
                f"Refused: decomposition depth cap ({self.cfg.max_depth}) reached for "
                f"this branch. Reject the parent node instead of splitting again.",
                is_error=True,
            )
        meta = {"plan": a["plan"]} if a.get("plan") else {}
        if parent:
            meta.update(provenance="lemma", source=f"step towards {parent.name}")
        if a.get("open_problem"):
            # Only beneath an open problem: elsewhere the flag would just be a
            # way to make a node unrejectable.
            if not (parent and parent.meta.get("open_problem")):
                return ToolOutcome(
                    "Refused: `open_problem` is only for pieces of an open problem.",
                    is_error=True,
                )
            meta["open_problem"] = True
            meta["max_decompositions"] = int(parent.meta.get("max_decompositions", 6))
        res = self.kb.add_declaration(
            name=a.get("name", ""),
            kind=a.get("kind", "theorem"),
            topic=a.get("topic") or (parent.topic if parent else self._default_topic),
            statement=a.get("statement", ""),
            body=a.get("body", ""),
            informal=a.get("informal", ""),
            doc=a.get("doc", ""),
            depends_on=a.get("depends_on") or [],
            depth=depth,
            interest=parent.interest if parent else 3.0,
            origin="manager",
            meta=meta,
        )
        if not res.ok or res.node is None:
            return ToolOutcome(f"Rejected: {res.reason}", is_error=True)
        linked = []
        targets = list(a.get("blocks") or [])
        if parent and parent.name not in targets:
            targets.append(parent.name)
        for t in targets:
            dep = self.store.by_name(t)
            if dep is None:
                linked.append(f"(no node named {t})")
                continue
            try:
                self.store.add_edge(res.node.id, dep.id, kind="lemma_of")
                linked.append(t)
            except ValueError as e:
                linked.append(f"({t}: {e})")
        self._added.append(res.node.name)
        return ToolOutcome(
            f"Added `{res.node.name}` [{res.node.status}, depth {depth}]; "
            f"now blocks: {', '.join(linked) or '(nothing)'}"
        )

    def _rename(self, a: dict) -> ToolOutcome:
        node = self.store.by_name(a.get("name", ""))
        if node is None:
            return ToolOutcome("Unknown node name.", is_error=True)
        res = self.kb.rename(
            node,
            a.get("new_name", ""),
            statement=a.get("statement", ""),
            proof=a.get("proof", ""),
            informal=a.get("informal", ""),
            doc=a.get("doc", ""),
            reason=a.get("reason", ""),
        )
        if not res.ok or res.node is None:
            return ToolOutcome(f"Refused: {res.reason}", is_error=True)
        return ToolOutcome(
            f"`{node.name}` renamed to `{res.node.name}`; re-verified in Lean "
            f"[{res.node.status}]."
        )

    def _link(self, a: dict) -> ToolOutcome:
        src = self.store.by_name(a.get("dependency", ""))
        dst = self.store.by_name(a.get("dependent", ""))
        if src is None or dst is None:
            return ToolOutcome("Unknown node name.", is_error=True)
        try:
            self.store.add_edge(src.id, dst.id)
        except ValueError as e:
            return ToolOutcome(f"Refused: {e}", is_error=True)
        return ToolOutcome(f"`{dst.name}` now depends on `{src.name}`.")

    def _set_status(self, a: dict) -> ToolOutcome:
        node = self.store.by_name(a.get("name", ""))
        if node is None:
            return ToolOutcome("Unknown node name.", is_error=True)
        if node.status == "proved":
            return ToolOutcome(
                "Refused: proved nodes are not retracted here.", is_error=True
            )
        if a["status"] == "rejected":
            if (
                node.meta.get("open_problem")
                and node.meta.get("open_problem_id")
                and node.attempts == 0
            ):
                # A fresh machine formalization of a listed problem. Whether it
                # says what the problem says is exactly triage's call, and an
                # unfaithful one must go rather than be parked as "needs help".
                # The list entry stays open for another attempt.
                meta = dict(node.meta)
                meta.pop("open_problem", None)
                self.store.update(node.id, meta=meta)
                self.kb.reject(self.store.get(node.id) or node, self._reason(a),
                               verdict=self._verdict(a))
                return ToolOutcome(f"`{node.name}` rejected.")
            if node.meta.get("open_problem"):
                # Parking is the decomposition budget's call, not a judgement:
                # "it is open" is true of an open problem on every visit.
                return ToolOutcome(
                    f"Refused: `{node.name}` is an open problem, kept open on "
                    f"purpose. Add partial results with `add_lemma` instead; it "
                    f"is parked automatically when its decomposition budget is spent.",
                    is_error=True,
                )
            self.kb.reject(node, self._reason(a), verdict=self._verdict(a))
            return ToolOutcome(f"`{node.name}` rejected.")
        self.store.update(
            node.id, status="stated", attempts=0, last_error=a.get("reason", "")
        )
        return ToolOutcome(f"`{node.name}` returned to the prove queue.")

    @staticmethod
    def _verdict(a: dict) -> str | None:
        """The memory verdict a rejection carries; None: read it off the reason."""
        return _VERDICTS.get(a.get("verdict"))

    @staticmethod
    def _reason(a: dict) -> str:
        reason = a.get("reason", "")
        if a.get("verdict") == "duplicate" and a.get("duplicate_of"):
            reason = f"duplicate of `{a['duplicate_of']}`: {reason}"
        return reason

    def _submit(self, a: dict) -> ToolOutcome:
        return ToolOutcome(
            "Decision recorded.",
            done=True,
            result={
                "summary": a.get("summary", ""),
                "focus_topic": a.get("focus_topic") or None,
                "guidance": a.get("guidance", ""),
                "outcome": a.get("outcome", "no_action"),
                "added": list(self._added),
            },
        )

    # --------------------------------------------------------------- drivers
    def decompose(
        self, node: Node, escalation: dict[str, Any] | None = None
    ) -> AgentRun:
        self._parent = node
        self._default_topic = node.topic
        self._added = []
        esc = ""
        if escalation:
            lemmas = "\n".join(
                f"- {l.get('name')} : {l.get('informal','')}\n  {l.get('statement','')}\n"
                f"  (needed because: {l.get('why','')})"
                for l in escalation.get("lemmas", [])
            )
            esc = (
                f"\n### The Prover's escalation\n"
                f"Blocked on: {escalation.get('blocked_on','(unspecified)')}\n"
                f"Plan: {escalation.get('plan','')}\n"
                f"Lemmas it asked for:\n{lemmas}\n"
                f"\nThese are a proposal, not a decision. Check each one: does it "
                f"type-check, is it actually easier than the parent, and do they "
                f"really compose back to the parent?\n"
            )
        prompt = f"""\
Task: **decompose a stuck node**.

Node `{node.name}` (topic {node.topic}, depth {node.depth}, {node.attempts} failed
attempts) could not be proved.

Informal statement: {node.informal}

```lean
{node.statement.strip()}
```

Last Lean error recorded:
```
{(node.last_error or "(none)")[:2500]}
```
{esc}
{self.kb.prover_context(node)}
{self.kb.memory.decomposition_history(node)}

{OPEN_DECOMPOSE if node.meta.get("open_problem") else ""}
Decide what to do. Either
  * add a ladder of lemmas with `add_lemma` (each `blocks` this node), so the
    Prover gets a sequence of tractable steps, or
  * `set_node_status` it to `rejected` if the target is out of reach or the
    statement is wrong, or
  * `set_node_status` it back to `stated` if the failure was incidental and a
    fresh attempt with a hint is the right move.

When you retire it, give the `verdict`: it is remembered against the
statement, so nobody spends a budget on it again under another name. When you
add lemmas and earlier decompositions are listed above, each new lemma should
get around something that failed there -- say what in its `plan`.

Then call `submit_decision`.
"""
        return self.run(prompt, max_turns=self.cfg.manager_max_turns, node_id=node.id)

    def triage(self, nodes: Sequence[Node], coverage: str) -> AgentRun:
        self._parent = None
        self._default_topic = nodes[0].topic if nodes else ""
        self._added = []
        listing = "\n\n".join(_triage_entry(n, self.kb.memory) for n in nodes)
        prompt = f"""\
Task: **triage newly proposed statements**.

These type-check but have not been reviewed. For each, decide whether it earns a
place in the knowledge base. Reject (with `set_node_status`) anything that is a
duplicate of an existing node or of Mathlib, is vacuous or trivially true, is
unfaithful to the mathematics it claims to capture, or is not worth proving. Use
`kb_search` and `mathlib_find_decl` -- do not judge from memory.

**Is the name worth what it promises?** A knowledge base is browsed by name, so
a name is a claim. Two ways it can overpromise, and you have to catch the second:

* it names something the statement merely quantifies over -- `p_subset_np_inter_conp`
  about arbitrary predicates `P NP`. The Proposer is refused this mechanically,
  so you should rarely see it;
* it invokes a *named result* the statement does not prove -- `konig_...` on
  something weaker than Konig's theorem, `..._pumping_lemma` on a statement with
  no decomposition in it, `CoNP` on a definition that is not the class coNP.
  No check catches this but you. When a name points at a theorem of the field,
  read the statement and ask whether that is what it proves. If it is a step
  toward it, the name should say so; if it is a schematic skeleton awaiting real
  definitions, the name should be the schematic one. Rename it with the reason,
  or reject it.

Judge each statement by the provenance it claims:

* `literature` -- check it against the source. `paper_search` and `paper_read`
  are for exactly this. A citation to a theorem number that says something else
  is worse than no citation. Definitions arrive only under this provenance, so a
  definition whose source does not define that concept is the single most
  damaging thing that can enter the graph.
* `lemma` -- check it is genuinely a step toward the target it names, and is not
  a duplicate of something already proved.
* `original` -- there is no source to check it against, so judge it on the
  `rationale`: is it worth proving? Originating a statement is the Proposer's
  job and you should accept the good ones.
* an `original` **definition** is the one case worth real work. Proposing a
  concept nobody has studied is legitimate, and the Proposer had to record its
  search in `prior_art` before it could submit -- but that search only proves the
  question was asked, not that the answer was right. **You** decide whether the
  concept is really new. Run the search yourself: `mathlib_find_decl` and
  `mathlib_grep` for the notion under every name it might carry, `kb_search` for
  it here. If it already exists, reject the node and say which existing concept
  it duplicates, so the Proposer can rebuild on that one -- a private restatement
  is cut off from every lemma the library proves about the real thing, and
  everything built on it inherits the problem silently. If it genuinely does not
  exist, accept it, and check it has the sanity lemmas that show something
  satisfies it.

Pay particular attention to new **definitions**: they are already marked proved
(they only had to elaborate), so a bad definition silently poisons everything
built on it. If a definition looks wrong or lacks sanity lemmas, reject it or add
the missing sanity lemmas with `add_lemma`.

If a statement is fine but its dependency edges are missing, add them with
`link_dependency`.

When you reject, give the `verdict` -- `duplicate` (and `duplicate_of`),
`trivial`, `vacuous`, `ill_formed`, `false`, `unfaithful`, `not_worth` -- because
it is remembered against the statement itself and stops the same claim coming
back under another name. Only `misnamed` records nothing; prefer renaming.

Each entry carries what the round-trip check found, in both directions: an
independent reading of the Lean by a model that was not shown the English, and an
independent formalization of the English by one that was not shown the Lean.
Where the reading and the informal statement pull apart, or the statement is
flagged vacuous, trust the reading -- it describes what will actually be proved.
Where the two Lean statements pull apart, or the check reports the English as
ambiguous, the informal text is usually what needs rewriting: a caption that
admits two formalizations cannot be checked against either. A node whose check
reports `error` was never verified at all; read that one yourself.

{listing}

### Coverage
{coverage}

Finish with `submit_decision`, and set `focus_topic` to whichever area most needs
attention next.
"""
        return self.run(prompt, max_turns=self.cfg.manager_max_turns)

    def direct(self, coverage: str, recent: str, default_topic: str = "") -> AgentRun:
        self._parent = None
        self._default_topic = default_topic
        self._added = []
        prompt = f"""\
Task: **set the direction for the next round**.

### Coverage
{coverage}

### Recent activity
{recent}

Look at where the knowledge base is thin, where it is blocked, and where it is
about to reach something worth reaching. You may fix graph problems you find
(missing edges, nodes stuck behind rejected dependencies, duplicates), but the
main deliverable is a `focus_topic` plus a paragraph of `guidance` telling the
Proposer what to build next and why.
"""
        return self.run(prompt, max_turns=self.cfg.manager_max_turns)
