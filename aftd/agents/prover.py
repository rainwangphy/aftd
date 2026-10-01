"""The Prover: proves exactly one node, or escalates in a structured way."""

from __future__ import annotations

from typing import Any

from ..kb import KnowledgeBase
from ..prompts import PROVER_SYSTEM
from ..retrieval import Retrieval
from ..store import Node
from .base import Agent, AgentRun, Tool, ToolOutcome
from .common import check_statement_tool, lean_check_tool, retrieval_tools

_STR = {"type": "string"}

LEMMA_SCHEMA = {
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
        "informal": _STR,
        "statement": {**_STR, "description": "Lean signature, no `:=`"},
        "body": {**_STR, "description": "definitions only"},
        "why": {**_STR, "description": "how the main proof uses this"},
        "depends_on": {"type": "array", "items": _STR},
    },
    "required": ["name", "statement", "informal", "why"],
}


class Prover(Agent):
    name = "prover"

    def __init__(
        self, cfg, spec, llm, store, kb: KnowledgeBase, retrieval: Retrieval, log=None
    ):
        super().__init__(cfg, spec, llm, store, log)
        self.kb = kb
        self.retrieval = retrieval
        self.node: Node | None = None
        self.attempts_here = 0

    def system_prompt(self) -> str:
        return PROVER_SYSTEM

    def tools(self) -> list[Tool]:
        return [
            *retrieval_tools(self.retrieval),
            lean_check_tool(self.kb.env),
            check_statement_tool(self.kb.env),
            Tool(
                "submit_proof",
                "Submit the finished proof of the target statement. It is compiled "
                "and its axioms are checked; if anything fails you get Lean's output "
                "back and can keep working. `sorry` is never accepted here.",
                {
                    "type": "object",
                    "properties": {
                        "proof": {
                            **_STR,
                            "description": "the body only: `:= by ...` or `:= term`",
                        },
                        "helper_lemmas": {
                            **_STR,
                            "description": "optional private lemmas, full "
                            "declarations, placed before the "
                            "target",
                        },
                    },
                    "required": ["proof"],
                },
                self._submit,
            ),
            Tool(
                "request_decomposition",
                "Escalate: the statement needs facts that do not exist yet. Give the "
                "lemmas you need (type-checked with check_statement) and the plan for "
                "assembling them. The Manager adds them to the graph and this node "
                "comes back once they are proved.",
                {
                    "type": "object",
                    "properties": {
                        "lemmas": {
                            "type": "array",
                            "items": LEMMA_SCHEMA,
                            "minItems": 1,
                        },
                        "plan": {
                            **_STR,
                            "description": "how the target follows once these hold",
                        },
                        "blocked_on": {
                            **_STR,
                            "description": "the specific step you could not do",
                        },
                    },
                    "required": ["lemmas", "plan"],
                },
                self._decompose,
            ),
            Tool(
                "report_problem",
                "The statement itself is wrong: false, ill-formed, vacuous, or a "
                "duplicate of something already proved. Do not use this because the "
                "proof is merely hard -- use request_decomposition for that.",
                {
                    "type": "object",
                    "properties": {
                        "kind": {
                            "type": "string",
                            "enum": [
                                "false",
                                "ill_formed",
                                "vacuous",
                                "duplicate",
                                "unreachable",
                            ],
                        },
                        "explanation": {
                            **_STR,
                            "description": "counterexample or precise reason",
                        },
                        "suggested_fix": _STR,
                    },
                    "required": ["kind", "explanation"],
                },
                self._problem,
            ),
        ]

    # ----------------------------------------------------------------- tools
    def _submit(self, a: dict) -> ToolOutcome:
        assert self.node is not None
        self.attempts_here += 1
        proof = a.get("proof", "")
        helpers = a.get("helper_lemmas", "") or ""
        if not proof.strip():
            return ToolOutcome("Empty proof.", is_error=True)
        check = self.kb.verify_proof(self.node, proof, helpers)
        if check.verified:
            if not self.kb.accept_proof(self.node, proof, helpers, check=check):
                return ToolOutcome(
                    "REJECTED -- the REPL accepted it, the offline build did not.\n"
                    + self.kb.last_rejection,
                    is_error=True,
                )
            return ToolOutcome(
                f"VERIFIED. Lean accepted the proof in {check.elapsed:.2f}s; "
                f"axioms: {sorted({x for v in check.axioms.values() for x in v})}.",
                done=True,
                result={"kind": "proved", "elapsed": check.elapsed},
            )
        report = check.report()
        self.store.update(self.node.id, last_error=report[:6000])
        return ToolOutcome(
            "REJECTED -- this is not yet a proof.\n"
            + report
            + "\n\nKeep working: use lean_check to isolate the failing step."
        )

    def _decompose(self, a: dict) -> ToolOutcome:
        return ToolOutcome(
            "Escalation recorded. The Manager will review these lemmas and add them "
            "to the graph.",
            done=True,
            result={
                "kind": "decompose",
                "lemmas": a.get("lemmas", []),
                "plan": a.get("plan", ""),
                "blocked_on": a.get("blocked_on", ""),
            },
        )

    def _problem(self, a: dict) -> ToolOutcome:
        return ToolOutcome(
            "Problem report recorded; the Manager will triage this node.",
            done=True,
            result={
                "kind": "problem",
                "problem": a.get("kind"),
                "explanation": a.get("explanation", ""),
                "suggested_fix": a.get("suggested_fix", ""),
            },
        )

    # ---------------------------------------------------------------- driver
    def prove(self, node: Node) -> AgentRun:
        self.node = node
        self.attempts_here = 0
        context = self.kb.prover_context(node)
        prompt = f"""\
Prove this statement in Lean 4.

Topic: {node.topic}
Name: `{node.name}`
Informal statement: {node.informal or "(none given)"}
Previous attempts on this node: {node.attempts}

```lean
{node.statement.strip()} := by
  sorry
```

The declaration name and signature above are fixed. Replace only the proof.

{context}

Start by orienting yourself with `lean_check` -- inspect the definitions involved,
try `exact?` / `apply?` on the goal, and see what `simp` reduces it to. Then build
the proof top-down with `sorry` placeholders and fill them in. Finish with
`submit_proof`, or escalate with `request_decomposition` if a genuinely missing
lemma blocks you.
"""
        return self.run(prompt, max_turns=self.cfg.prover_max_turns, node_id=node.id)
