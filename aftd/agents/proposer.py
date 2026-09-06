"""The Proposer: turns a topic assignment into type-checked Lean statements."""

from __future__ import annotations

from typing import Any

from ..kb import KnowledgeBase
from ..prompts import PROPOSER_SYSTEM
from ..retrieval import Retrieval
from .base import Agent, AgentRun, Tool, ToolOutcome
from .common import check_statement_tool, lean_check_tool, retrieval_tools

_STR = {"type": "string"}

STATEMENT_SCHEMA = {
    "type": "object",
    "properties": {
        "name": {
            **_STR,
            "description": "unique lower_snake_case name (PascalCase for types)",
        },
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
        "informal": {
            **_STR,
            "description": "the statement in one or two English sentences",
        },
        "doc": {**_STR, "description": "one-line Lean docstring"},
        "statement": {
            **_STR,
            "description": "Lean signature up to but not including `:=`",
        },
        "body": {**_STR, "description": "definitions only: `:= ...` or `where ...`"},
        "depends_on": {
            "type": "array",
            "items": _STR,
            "description": "names of existing knowledge-base nodes this uses",
        },
        "difficulty": {
            "type": "string",
            "enum": ["easy", "medium", "hard", "research"],
        },
        "interest": {
            "type": "number",
            "description": "1 (routine) to 5 (landmark result)",
        },
        "plan": {**_STR, "description": "optional proof sketch for the Prover"},
    },
    "required": ["name", "kind", "informal", "statement", "difficulty", "interest"],
}


class Proposer(Agent):
    name = "proposer"

    def __init__(
        self, cfg, spec, llm, store, kb: KnowledgeBase, retrieval: Retrieval, log=None
    ):
        super().__init__(cfg, spec, llm, store, log)
        self.kb = kb
        self.retrieval = retrieval
        self._accepted: list[dict[str, Any]] = []

    def system_prompt(self) -> str:
        return PROPOSER_SYSTEM

    def tools(self) -> list[Tool]:
        return [
            *retrieval_tools(self.retrieval),
            lean_check_tool(self.kb.env),
            check_statement_tool(self.kb.env),
            Tool(
                "submit_statements",
                "Submit the batch. Each statement is re-checked and inserted into "
                "the dependency graph. Statements that fail are reported back and "
                "you can fix and resubmit.",
                {
                    "type": "object",
                    "properties": {
                        "statements": {
                            "type": "array",
                            "items": STATEMENT_SCHEMA,
                            "minItems": 1,
                        },
                        "notes": {
                            **_STR,
                            "description": "what this batch is aiming at",
                        },
                    },
                    "required": ["statements"],
                },
                self._submit,
            ),
        ]

    # ------------------------------------------------------------------ tool
    def _submit(self, a: dict) -> ToolOutcome:
        items = a.get("statements") or []
        topic = self._topic
        accepted, rejected = [], []
        for it in items:
            meta = {
                "difficulty": it.get("difficulty", "medium"),
                "proposer_notes": a.get("notes", ""),
            }
            if it.get("plan"):
                meta["plan"] = it["plan"]
            res = self.kb.add_declaration(
                name=it.get("name", ""),
                kind=it.get("kind", "theorem"),
                topic=it.get("topic") or topic,
                statement=it.get("statement", ""),
                body=it.get("body", ""),
                informal=it.get("informal", ""),
                doc=it.get("doc", ""),
                depends_on=it.get("depends_on") or [],
                interest=float(it.get("interest", 3) or 3),
                origin="proposer",
                meta=meta,
            )
            if res.ok and res.node:
                accepted.append(res.node)
            else:
                rejected.append((it.get("name", "?"), res.reason))

        lines = []
        if accepted:
            lines.append(
                f"Accepted {len(accepted)}: "
                + ", ".join(f"{n.name} [{n.status}]" for n in accepted)
            )
        if rejected:
            lines.append(f"Rejected {len(rejected)}:")
            lines += [f"  {n}: {why}" for n, why in rejected]
        if not accepted:
            lines.append(
                "Nothing was accepted. Fix the problems above and call "
                "submit_statements again."
            )
        self._accepted = [
            {"id": n.id, "name": n.name, "status": n.status} for n in accepted
        ]
        return ToolOutcome(
            "\n".join(lines),
            done=bool(accepted),
            result={
                "accepted": self._accepted,
                "rejected": [{"name": n, "reason": r} for n, r in rejected],
            },
        )

    # ---------------------------------------------------------------- driver
    def propose(
        self,
        *,
        topic: str,
        topic_title: str,
        topic_desc: str,
        coverage: str,
        existing: str,
        frontier: str,
        batch: int,
        domain: str = "",
        domain_title: str = "",
        domain_desc: str = "",
        mathlib_hint: str = "",
        guidance: str = "",
    ) -> AgentRun:
        self._topic = topic
        guidance_block = (
            f"Manager guidance for this round:\n{guidance}\n" if guidance else ""
        )
        hint_block = (
            f"\n### What already exists in Mathlib for this domain\n"
            f"{mathlib_hint}\n"
            if mathlib_hint
            else ""
        )
        prompt = f"""\
Propose {batch} new declarations for the topic **{topic}** ({topic_title}),
in the domain **{domain}** ({domain_title}).

The domain:
{domain_desc}

Scope of this topic:
{topic_desc}
{hint_block}
{guidance_block}### What this topic already contains
{existing or "(nothing yet -- this area needs its foundations first)"}

### Open statements currently waiting to be proved (do not duplicate these)
{frontier or "(none)"}

### Overall coverage
{coverage}

Survey first, then type-check every statement with `check_statement`, then call
`submit_statements`. Aim for a batch that is provable in the near term: prefer
statements whose dependencies are already proved, and when you propose something
hard, propose the ladder of lemmas beneath it in the same batch with
`depends_on` wired up.
"""
        return self.run(prompt, max_turns=self.cfg.proposer_max_turns)
