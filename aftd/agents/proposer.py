"""The Proposer: turns a topic assignment into type-checked Lean statements."""

from __future__ import annotations

from typing import Any

from ..kb import KnowledgeBase
from ..literature import Corpus
from ..prompts import PROPOSER_SYSTEM
from ..retrieval import Retrieval
from ..roundtrip import RoundTrip, RoundTripResult
from .base import Agent, AgentRun, Tool, ToolOutcome
from .common import (
    check_statement_tool,
    compose_decl,
    lean_check_tool,
    literature_tools,
    retrieval_tools,
)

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
            "description": "the statement in one or two English sentences, in the "
            "terminology the literature uses. This is compared against a blind "
            "back-translation of your Lean, so state it precisely.",
        },
        "source": {
            **_STR,
            "description": "where this comes from: a corpus path, a reference from "
            "the task prompt (`Sipser, Thm 4.11`), an arXiv id, a Mathlib module, "
            "or `folklore` for a routine lemma. Do not invent one.",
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
    "required": [
        "name",
        "kind",
        "informal",
        "source",
        "statement",
        "difficulty",
        "interest",
    ],
}


class Proposer(Agent):
    name = "proposer"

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
        roundtrip: RoundTrip | None = None,
    ):
        super().__init__(cfg, spec, llm, store, log)
        self.kb = kb
        self.retrieval = retrieval
        self.corpus = corpus or Corpus(cfg.papers_dir)
        self.roundtrip = roundtrip
        self._accepted: list[dict[str, Any]] = []
        # How many times each name has been round-tripped in this call. The
        # back-and-forth is the point, but it has to terminate.
        self._rounds: dict[str, int] = {}

    def system_prompt(self) -> str:
        return PROPOSER_SYSTEM

    def tools(self) -> list[Tool]:
        return [
            *retrieval_tools(self.retrieval),
            *literature_tools(self.corpus, allow_fetch=self.cfg.papers_fetch),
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
    def _round_trip(self, it: dict) -> tuple[RoundTripResult | None, str]:
        """Gate one candidate on the Lean -> English -> comparison check.

        Returns the result and, when it should not be inserted, the text sent
        back to the agent. A check that could not *run* (an API failure, say)
        must not silently become a rejection: the statement goes in flagged, and
        the Manager sees the flag at triage.
        """
        if not (self.roundtrip and self.cfg.roundtrip):
            return None, ""
        name = (it.get("name") or "?").strip()
        used = self._rounds.get(name, 0)
        budget = self.cfg.roundtrip_max_rounds
        if used >= budget:
            return None, (
                f"dropped: this declaration has failed the round-trip check "
                f"{used} times in this call, which is the whole budget. Do not "
                f"resubmit it. Propose something you can state exactly instead."
            )
        kind = it.get("kind", "theorem")
        # A theorem is read back from its signature alone. `compose_decl` would
        # append `:= by sorry`, which is not part of what the theorem claims and
        # only invites the reader to remark on the missing proof. A definition is
        # the opposite: its body *is* its content, so it goes in whole.
        lean = (
            it.get("statement", "").strip().rstrip(":=").rstrip()
            if kind == "theorem"
            else compose_decl(it.get("statement", ""), it.get("body", ""))
        )
        result = self.roundtrip.check(
            name=name, kind=kind, lean=lean, informal=it.get("informal", "")
        )
        result.rounds = used + 1
        self.store.log(
            "proposer",
            "roundtrip",
            None,
            name=name,
            verdict=result.verdict,
            vacuous=result.vacuous,
            round=result.rounds,
            reading=result.reading[:800],
            issues=result.issues,
        )
        if result.verdict == "error":
            return result, ""  # inserted, flagged for triage
        if result.ok:
            return result, ""
        self._rounds[name] = used + 1
        left = budget - self._rounds[name]
        tail = (
            f"\n  You have {left} more round(s) for this declaration."
            if left > 0
            else "\n  That was your last round for this declaration; it will not "
            "be accepted again in this call."
        )
        return result, result.report() + tail

    def _submit(self, a: dict) -> ToolOutcome:
        items = a.get("statements") or []
        topic = self._topic
        accepted, rejected = [], []
        for it in items:
            rt, refusal = self._round_trip(it)
            if refusal:
                rejected.append((it.get("name", "?"), refusal))
                continue
            meta = {
                "difficulty": it.get("difficulty", "medium"),
                "proposer_notes": a.get("notes", ""),
                "source": (it.get("source") or "").strip(),
            }
            if it.get("plan"):
                meta["plan"] = it["plan"]
            informal = (it.get("informal") or "").strip()
            if rt is not None:
                meta["roundtrip"] = rt.to_meta()
                # `imprecise` means the Lean is right and the English oversold
                # it. Storing the claim rather than the verified reading is how
                # a knowledge base ends up with captions that do not match their
                # theorems, so the agreed text wins.
                if rt.verdict == "imprecise" and rt.agreed_informal:
                    meta["proposer_informal"] = informal
                    informal = rt.agreed_informal
            res = self.kb.add_declaration(
                name=it.get("name", ""),
                kind=it.get("kind", "theorem"),
                topic=it.get("topic") or topic,
                statement=it.get("statement", ""),
                body=it.get("body", ""),
                informal=informal,
                doc=it.get("doc", ""),
                depends_on=it.get("depends_on") or [],
                interest=float(it.get("interest", 3) or 3),
                origin="proposer",
                meta=meta,
            )
            if res.ok and res.node:
                accepted.append((res.node, rt))
            else:
                rejected.append((it.get("name", "?"), res.reason))

        lines = []
        if accepted:
            lines.append(f"Accepted {len(accepted)}:")
            for node, rt in accepted:
                note = ""
                if rt is not None and rt.verdict == "imprecise":
                    note = (
                        "; round-trip: your English was looser than your Lean, so "
                        f"the stored statement is the read-back one -- {rt.reading.strip()[:200]}"
                    )
                elif rt is not None and rt.verdict == "error":
                    note = "; round-trip check could not run -- flagged for triage"
                lines.append(f"  {node.name} [{node.status}]{note}")
        if rejected:
            lines.append(f"Rejected {len(rejected)}:")
            lines += [f"  {n}: {why}" for n, why in rejected]
        if not accepted:
            lines.append(
                "Nothing was accepted. Fix the problems above and call "
                "submit_statements again."
            )
        self._accepted = [
            {
                "id": n.id,
                "name": n.name,
                "status": n.status,
                "roundtrip": rt.verdict if rt else "off",
            }
            for n, rt in accepted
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
        sources: tuple[str, ...] = (),
    ) -> AgentRun:
        self._topic = topic
        self._rounds = {}
        guidance_block = (
            f"Manager guidance for this round:\n{guidance}\n" if guidance else ""
        )
        hint_block = (
            f"\n### What already exists in Mathlib for this domain\n"
            f"{mathlib_hint}\n"
            if mathlib_hint
            else ""
        )
        refs = "\n".join(f"- {x}" for x in sources)
        corpus_note = (
            "The local corpus is empty for this topic. Formalize the statements as "
            "these references state them, from what you know of them, and cite the "
            "reference in `source`. If a modern result you want is on arXiv, "
            "`paper_fetch` it and read it."
            if self.corpus.is_empty()
            else "Use `paper_index`, `paper_search` and `paper_read` to work from "
            "the corpus; `paper_fetch` pulls an arXiv paper you need but do not have."
        )
        source_block = (
            f"\n### Canonical references for this topic\n"
            f"These are what researchers in the area actually read. Match their\n"
            f"definitions, their hypotheses and their names.\n{refs}\n\n"
            f"{corpus_note}\n"
            if refs
            else ""
        )
        prompt = f"""\
Propose {batch} new declarations for the topic **{topic}** ({topic_title}),
in the domain **{domain}** ({domain_title}).

The domain:
{domain_desc}

Scope of this topic:
{topic_desc}
{source_block}{hint_block}
{guidance_block}### What this topic already contains
{existing or "(nothing yet -- this area needs its foundations first)"}

### Open statements currently waiting to be proved (do not duplicate these)
{frontier or "(none)"}

### Overall coverage
{coverage}

Survey the knowledge base and Mathlib, read the sources for how the field states
what you are about to formalize, type-check every statement with
`check_statement`, then call `submit_statements`. Aim for a batch that is
provable in the near term: prefer statements whose dependencies are already
proved, and when you propose something hard, propose the ladder of lemmas
beneath it in the same batch with `depends_on` wired up.

Expect the round-trip check to send some of them back. Leave yourself the turns
to fix and resubmit -- that exchange is where the formalization actually gets
right, and anything still unsubmitted when the budget runs out is discarded.
"""
        return self.run(prompt, max_turns=self.cfg.proposer_max_turns)
