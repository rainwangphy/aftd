"""The Prover: proves exactly one node, or escalates in a structured way."""

from __future__ import annotations

from ..kb import KnowledgeBase, Node
from ..search import Retrieval
from .base import Agent, AgentRun, Tool, ToolOutcome
from .prompts import COMPUTING_PROVER, PROVER_SYSTEM
from .tools import (
    check_statement_tool,
    compute_tool,
    computing,
    computing_text,
    experiment_tool,
    lean_check_tool,
    memory_ask_tools,
    memory_search_tool,
    retrieval_tools,
)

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


FIRST_HAND = """
This statement has been tried before; what was tried is above. Do not repeat a
route listed as ruled out unless you can say what is different this time. If
the statement is hard, first write the informal proof as a list of facts, and
pin each one to a Mathlib or knowledge-base lemma (`exact?`, `mathlib_find_decl`)
or mark it missing -- the missing ones are what `request_decomposition` asks for.
"""



def _provenance_line(node) -> str:
    """Where the statement comes from: a published theorem is proved, not doubted."""
    prov = (node.meta.get("provenance") or "").strip()
    source = (node.meta.get("source") or "").strip()
    if prov == "literature":
        return (f"Provenance: a published theorem ({source or 'source not given'}). It is "
                f"true as the paper states it; prove it.")
    if prov == "original":
        return "Provenance: an original statement, new here; nobody has checked it."
    if prov:
        return f"Provenance: {prov}."
    return ""

class Prover(Agent):
    name = "prover"

    def __init__(
        self, cfg, spec, llm, store, kb: KnowledgeBase, retrieval: Retrieval, log=None
    ):
        super().__init__(cfg, spec, llm, store, log)
        self.kb = kb
        self.retrieval = retrieval
        self.node: Node | None = None
        # What this attempt has to leave behind for the next one, whatever
        # happens: the approach, where it stuck, what it ruled out, the last
        # candidate Lean saw. Collected from every terminal tool and from
        # `record_attempt`.
        self.debrief: dict = {}

    def base_prompt(self) -> str:
        """The prover's policy: the improver's promoted text (aftd/improve.py,
        state/policy/prover_system.md) when there is one, else PROVER_SYSTEM."""
        from ..improve import prover_policy
        return prover_policy(self.cfg)

    def system_prompt(self) -> str:
        return self.base_prompt() + ("\n" + computing_text(self.cfg) + COMPUTING_PROVER
                                     if computing(self.cfg) else "")

    def tools(self) -> list[Tool]:
        helpers = (self.node.meta.get("helpers") or "") if self.node else ""
        return [
            *retrieval_tools(self.retrieval),
            lean_check_tool(self.kb.env, helpers),
            check_statement_tool(self.kb.env, helpers),
            memory_search_tool(self.kb.memory),
            *memory_ask_tools(self, topic=self.node.topic if self.node else ""),
            experiment_tool(
                self.kb.memory, self.kb.env, agent=self.name,
                topic=self.node.topic if self.node else "",
            ),
            *filter(None, [compute_tool(self.kb.memory, self.cfg, agent=self.name,
                                        topic=self.node.topic if self.node else "",
                                        max_runs=self.cfg.compute_max_runs_prover)]),
            self.debrief_tool(),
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
                        "approach": {
                            **_STR,
                            "description": "the idea of this proof in a sentence or "
                            "two -- kept in memory whether it verifies or not",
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
                        "approach": {
                            **_STR,
                            "description": "what you tried before escalating, and "
                            "why each route failed -- the next attempt reads this",
                        },
                        "ruled_out": {
                            "type": "array",
                            "items": _STR,
                            "description": "routes shown not to work, one per item",
                        },
                        "avoids": {
                            **_STR,
                            "description": "when earlier attempts are listed in your "
                            "context: which of their failures this plan gets around, and how",
                        },
                    },
                    "required": ["lemmas", "plan", "approach"],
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
                        "refutation": {
                            **_STR,
                            "description": "kind `false` only: a Lean proof body "
                            "(`:= by ...`) of the statement's negation, which is "
                            "built for you as `¬ (∀ <its binders>, <its conclusion>)`. "
                            "Verified, it settles the statement as false in Lean; "
                            "without it the claim stays a claim and the negation is "
                            "queued to be proved",
                        },
                        "approach": {
                            **_STR,
                            "description": "what you tried and what convinced you",
                        },
                    },
                    "required": ["kind", "explanation", "approach"],
                },
                self._problem,
            ),
            *([Tool(
                "request_escalation",
                "Hand the statement up to Claude Code, a stronger model: it is true "
                "as far as you can tell, but it needs an idea you do not have, and "
                "you cannot name the lemmas that would split it (if you can, use "
                "request_decomposition). Say what you tried and where each try "
                "got stuck.",
                {
                    "type": "object",
                    "properties": {"why": _STR, "tried": _STR},
                    "required": ["why", "tried"],
                },
                self._escalate,
            )] if self.cfg.claude_code else []),
        ]

    # ----------------------------------------------------------------- tools
    def _submit(self, a: dict) -> ToolOutcome:
        assert self.node is not None
        proof = a.get("proof", "")
        helpers = self.kb.proof_helpers(self.node, a.get("helper_lemmas", "") or "")
        if not proof.strip():
            return ToolOutcome("Empty proof.", is_error=True)
        self.debrief["candidate"] = (f"{helpers.strip()}\n\n" if helpers.strip() else "") + proof.strip()
        if a.get("approach"):
            self.debrief["approach"] = a["approach"]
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
        self.debrief.update(
            approach=a.get("approach", ""),
            stuck_at=a.get("blocked_on", ""),
            ruled_out=list(a.get("ruled_out") or []),
            lemmas_wanted=[l.get("name", "") for l in a.get("lemmas", [])],
            avoids=a.get("avoids", ""),
        )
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

    def _escalate(self, a: dict) -> ToolOutcome:
        return ToolOutcome("Handed up to Claude Code.", done=True,
                           result={"kind": "escalate", "why": (a.get("why") or "").strip(),
                                   "tried": (a.get("tried") or "").strip()})

    def _problem(self, a: dict) -> ToolOutcome:
        assert self.node is not None
        self.debrief.update(approach=a.get("approach", ""),
                            stuck_at=a.get("explanation", ""))
        refuted = ""
        if a.get("kind") == "false" and (a.get("refutation") or "").strip():
            res = self.kb.add_refutation(
                self.node, a["refutation"], a.get("explanation", ""), origin="prover"
            )
            if not res.ok:
                # Not terminal: a refutation that does not verify is a proof
                # attempt like any other, and the agent can fix it.
                return ToolOutcome(
                    "The refutation did not go through, so nothing is recorded yet:\n"
                    + res.reason[:4000]
                    + "\n\nFix it and call report_problem again, or report without "
                    "`refutation` to leave the negation queued for proof.",
                    is_error=True,
                )
            refuted = res.node.name if res.node else ""
        return ToolOutcome(
            (f"Refuted in Lean: `{refuted}` proves the negation; the statement is "
             f"recorded as disproved." if refuted else
             "Problem report recorded; the Manager will triage this node."),
            done=True,
            result={
                "kind": "problem",
                "problem": a.get("kind"),
                "explanation": a.get("explanation", ""),
                "suggested_fix": a.get("suggested_fix", ""),
                "refuted_by": refuted,
            },
        )

    def debrief_tool(self) -> Tool:
        return Tool(
            "record_attempt",
            "Leave a record for whoever tries this statement next: the approach you "
            "took, the exact step you are stuck on, routes you have ruled out, the "
            "lemmas you wish existed. Does not end your turn -- call it whenever "
            "your picture changes, and always before the budget runs out.",
            {
                "type": "object",
                "properties": {
                    "approach": _STR,
                    "stuck_at": _STR,
                    "ruled_out": {"type": "array", "items": _STR},
                    "lemmas_wanted": {"type": "array", "items": _STR},
                },
                "required": ["approach"],
            },
            self._record,
        )

    def _record(self, a: dict) -> ToolOutcome:
        for k in ("approach", "stuck_at"):
            if a.get(k):
                self.debrief[k] = a[k]
        for k in ("ruled_out", "lemmas_wanted"):
            if a.get(k):
                self.debrief[k] = list(dict.fromkeys([*self.debrief.get(k, []), *a[k]]))
        return ToolOutcome("Recorded.")

    # ---------------------------------------------------------------- driver
    def prove(self, node: Node) -> AgentRun:
        self.node = node
        self.debrief = {}
        context = self.kb.prover_context(node)
        prompt = f"""\
Prove this statement in Lean 4.

Topic: {node.topic}
Name: `{node.name}`
Informal statement: {node.informal or "(none given)"}
{_provenance_line(node)}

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
{FIRST_HAND if node.attempts or 'Earlier attempts' in context else ''}"""
        return self.run(prompt, max_turns=self.cfg.prover_max_turns, node_id=node.id)
