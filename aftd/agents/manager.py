"""The Manager: owns the dependency graph.

It is invoked in three modes by the scheduler -- decompose a stuck node, triage a
batch of new statements, or set the direction for the next round. All three use
the same tool set; only the task prompt differs.
"""

from __future__ import annotations

from typing import Any, Sequence

from ..kb import KnowledgeBase
from ..prompts import MANAGER_SYSTEM
from ..retrieval import Retrieval
from ..store import Node
from .base import Agent, AgentRun, Tool, ToolOutcome
from .common import check_statement_tool, lean_check_tool, retrieval_tools

_STR = {"type": "string"}


class Manager(Agent):
    name = "manager"

    def __init__(
        self, cfg, spec, llm, store, kb: KnowledgeBase, retrieval: Retrieval, log=None
    ):
        super().__init__(cfg, spec, llm, store, log)
        self.kb = kb
        self.retrieval = retrieval
        self._parent: Node | None = None
        self._default_topic: str = ""
        self._added: list[str] = []

    def system_prompt(self) -> str:
        return MANAGER_SYSTEM

    def tools(self) -> list[Tool]:
        return [
            *retrieval_tools(self.retrieval),
            lean_check_tool(self.kb.env),
            check_statement_tool(self.kb.env),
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
                    },
                    "required": ["name", "kind", "informal", "statement"],
                },
                self._add_lemma,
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
            self.kb.reject(node, a.get("reason", ""))
            return ToolOutcome(f"`{node.name}` rejected.")
        self.store.update(
            node.id, status="stated", attempts=0, last_error=a.get("reason", "")
        )
        return ToolOutcome(f"`{node.name}` returned to the prove queue.")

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

Decide what to do. Either
  * add a ladder of lemmas with `add_lemma` (each `blocks` this node), so the
    Prover gets a sequence of tractable steps, or
  * `set_node_status` it to `rejected` if the target is out of reach or the
    statement is wrong, or
  * `set_node_status` it back to `stated` if the failure was incidental and a
    fresh attempt with a hint is the right move.

Then call `submit_decision`.
"""
        return self.run(prompt, max_turns=self.cfg.manager_max_turns, node_id=node.id)

    def triage(self, nodes: Sequence[Node], coverage: str) -> AgentRun:
        self._parent = None
        self._default_topic = nodes[0].topic if nodes else ""
        self._added = []
        listing = "\n\n".join(
            f"- `{n.name}` [{n.kind}, {n.topic}, interest {n.interest}, "
            f"difficulty {n.meta.get('difficulty','?')}]\n"
            f"  {n.informal.strip()}\n"
            f"  ```lean\n  {n.statement.strip()}\n  ```"
            for n in nodes
        )
        prompt = f"""\
Task: **triage newly proposed statements**.

These type-check but have not been reviewed. For each, decide whether it earns a
place in the knowledge base. Reject (with `set_node_status`) anything that is a
duplicate of an existing node or of Mathlib, is vacuous or trivially true, is
unfaithful to the mathematics it claims to capture, or is not worth proving. Use
`kb_search` and `mathlib_find_decl` -- do not judge from memory.

Pay particular attention to new **definitions**: they are already marked proved
(they only had to elaborate), so a bad definition silently poisons everything
built on it. If a definition looks wrong or lacks sanity lemmas, reject it or add
the missing sanity lemmas with `add_lemma`.

If a statement is fine but its dependency edges are missing, add them with
`link_dependency`.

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
