"""The Proposer: turns a topic assignment into type-checked Lean statements."""

from __future__ import annotations

from typing import Any

from ..kb import KnowledgeBase, OpenProblems
from ..kb.candidates import Candidates
from ..kb.paper_results import PaperResults
from ..kb.open_problems import LINK_ROLES
from ..kb.questions import AXES, PATTERNS, check_axis, check_pitch, needs_axis, question_skill
from ..lean import DEFINITION_KINDS, name_overreach
from ..lean.source import negation_prop, statement_fingerprint
from ..search import Corpus, Retrieval
from .base import Agent, AgentRun, Tool, ToolOutcome
from .prompts import PROPOSER_SYSTEM
from .referee import Referee, Review, rank
from .roundtrip import RoundTrip, RoundTripResult
from .tools import (
    check_statement_tool,
    compose_decl,
    compute_tool,
    computing,
    computing_text,
    experiment_tool,
    lean_check_tool,
    literature_tools,
    memory_ask_tools,
    memory_search_tool,
    retrieval_tools,
)

# Word overlap above which a new statement counts as close to a remembered
# failure, and has to say how it differs.
NEAR_FAILURE = 0.5
# Word overlap below which a formalized question is no longer the question
# that was approved: sharpening the wording is fine, swapping the question not.
QUESTION_DRIFT = 0.25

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
        "provenance": {
            "type": "string",
            "enum": ["literature", "lemma", "original"],
            "description": "literature: a result or concept a source states, "
            "transcribed faithfully. lemma: a supporting step on the way to one. "
            "original: something you are originating -- a statement nobody wrote "
            "down, or a concept nobody has studied. An original DEFINITION also "
            "needs `prior_art`.",
        },
        "source": {
            **_STR,
            "description": "where this comes from: a corpus path, a reference from "
            "the task prompt (`Sipser, Thm 4.11`), an arXiv id, a Mathlib module, "
            "or `folklore` for a routine lemma. For `lemma` and `original`, cite "
            "what anchors the concepts and the target it serves. Do not invent one.",
        },
        "prior_art": {
            **_STR,
            "description": "required for an `original` definition: what you "
            "searched for before concluding this concept does not already exist "
            "-- the Mathlib names and knowledge-base queries you tried, and why "
            "what you found does not fit. Reinventing a concept under a new name "
            "is the failure this prevents.",
        },
        "rationale": {
            **_STR,
            "description": "for `original` statements: why this is worth proving "
            "and what it connects. This is what it is reviewed on, since there is "
            "no source to check it against.",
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
        "axis": {
            "type": "string",
            "enum": list(AXES),
            "description": "required for an `original` theorem: the axis along which it "
            "moves its baseline -- " + "; ".join(f"{k}: {v}" for k, v in AXES.items()),
        },
        "baseline": {
            **_STR,
            "description": "required for an `original` theorem: the known result it is a "
            "variation of -- a knowledge-base node name, a Mathlib name, or a cited "
            "theorem ('arXiv:2601.01234 Thm 3'). Lean is asked how the two relate.",
        },
        "delta": {
            **_STR,
            "description": "required for an `original` theorem: exactly what changed "
            "relative to the baseline, in one sentence",
        },
        "avoids": {
            **_STR,
            "description": "required when the statement is close to one memory "
            "records as failed (the task prompt lists them; `memory_search` finds "
            "more): name that statement and say what is different now and why it "
            "should succeed where that one did not",
        },
        "open_problem": {
            **_STR,
            "description": "when this formalizes an entry of the open-problem list: "
            "its id, e.g. `OP-12`",
        },
        "paper_result": {
            **_STR,
            "description": "when this states the paper result you were asked to "
            "formalize: its id, e.g. `PR-7` (on the main statement only)",
        },
        "open_problem_role": {
            "type": "string",
            "enum": list(LINK_ROLES),
            "description": "with `open_problem`: `statement` (the problem as posed), "
            "`negation` (its refutation, when you believe it false), `partial` "
            "(a special case or one direction) or `definition` (the quantity or "
            "notion it asks about)",
        },
    },
    "required": [
        "name",
        "kind",
        "informal",
        "provenance",
        "source",
        "statement",
        "difficulty",
        "interest",
    ],
}


PITCH_SCHEMA = {
    "type": "object",
    "properties": {
        "name": {**_STR, "description": "the lower_snake_case name the theorem will have"},
        "informal": {
            **_STR,
            "description": "the question, stated precisely in the terminology the "
            "literature uses: every hypothesis, the exact conclusion. This is what is "
            "scored, and what the formalization must then say.",
        },
        "axis": {"type": "string", "enum": list(AXES),
                 "description": "; ".join(f"{k}: {v}" for k, v in AXES.items())},
        "baseline": {
            **_STR,
            "description": "the known result it is a variation of -- a knowledge-base "
            "node name, a Mathlib name, or a cited theorem ('arXiv:2601.01234 Thm 3')",
        },
        "delta": {**_STR, "description": "exactly what changed relative to the baseline"},
        "rationale": {
            **_STR,
            "description": "who would care about the answer, and why the baseline's proof "
            "does not already give it",
        },
        "source": {**_STR, "description": "what anchors the concepts (corpus path, arXiv id)"},
        "plan": {**_STR, "description": "how one might prove it (or refute it), briefly"},
        "pattern": {"type": "string", "enum": list(PATTERNS),
                    "description": "how the question was found -- "
                    + "; ".join(f"{k}: {v}" for k, v in PATTERNS.items())},
        "evidence": {**_STR, "description": "what the computations showed, in a sentence"},
        "evidence_ids": {
            "type": "array", "items": {"type": "integer"},
            "description": "the ids of the `compute` or `experiment` runs of this call "
            "that the question rests on; the referee sees their code and output",
        },
        "no_computation": {
            **_STR,
            "description": "only when the question has no small cases to compute: why",
        },
        "avoids": {
            **_STR,
            "description": "required when it is close to a statement memory records as "
            "failed: name it and say what is different now",
        },
    },
    "required": ["name", "informal", "pattern", "axis", "baseline", "delta", "rationale"],
}


def _overlap(a: str, b: str) -> float:
    """Jaccard overlap of the words (three letters or more) of two texts."""
    wa = {w for w in "".join(c.lower() if c.isalnum() else " " for c in a).split() if len(w) > 2}
    wb = {w for w in "".join(c.lower() if c.isalnum() else " " for c in b).split() if len(w) > 2}
    return len(wa & wb) / len(wa | wb) if wa and wb else 0.0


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
        problems: OpenProblems | None = None,
        referee: Referee | None = None,
    ):
        super().__init__(cfg, spec, llm, store, log)
        self.kb = kb
        self.problems = problems
        # Scores the original questions of a batch; only the best go in.
        self.referee = referee
        self._kept: dict[str, Review] = {}  # name -> review, slot held this call
        self._kept_items: dict[str, tuple[dict, dict]] = {}  # name -> (item, axis meta)
        self._dead: dict[str, str] = {}  # approved, then refused once formalized
        self._inserted: set[str] = set()
        self._reviewed: dict[str, tuple[str, Review]] = {}  # name -> (statement, review)
        self._score_rounds = 0
        self._existing = ""
        self.retrieval = retrieval
        self.corpus = corpus or Corpus(cfg.papers_dir)
        self.roundtrip = roundtrip
        self._accepted: list[dict[str, Any]] = []
        # Set by `propose` when the topic has met its coverage target: the call
        # is not done until an original question has been accepted.
        self._need_original = False
        self._got_original = False
        # Set by `formalize`: the list entry this call turns into Lean, and the
        # day of the daily run that asked for it (recorded on every node).
        self._formalizing = None
        self._result = None  # set by `formalize_result`: the paper result this call states
        # Set by `propose(pitch_only=True)`: approved questions go to review
        # (kb/candidates.py) instead of being formalized in this call.
        self._pitch_only = False
        self._daily = ""
        self._declined = ""
        self._escalated: dict = {}
        self._topic = ""
        self._experiment_floor = 0  # attempts up to this id were there before the call
        # How many times each name has been round-tripped in this call. The
        # back-and-forth is the point, but it has to terminate.
        self._rounds: dict[str, int] = {}

    # The knowledge base's memory and store; a test's stand-in may have neither.
    @property
    def memory(self):
        return getattr(self.kb, "memory", None)

    @property
    def kb_store(self):
        return getattr(self.kb, "store", None)

    def system_prompt(self) -> str:
        return PROPOSER_SYSTEM + ("\n" + computing_text(self.cfg) if computing(self.cfg) else "")

    def tools(self) -> list[Tool]:
        extra = []
        if self._stating():
            extra.append(
                Tool(
                    "report_unformalizable",
                    "End this call without submitting: the problem cannot be stated "
                    "faithfully in Lean with what Mathlib and the knowledge base "
                    "provide (it needs a large new theory, or the source is too vague "
                    "to pin down). Say precisely what is missing. Use this only "
                    "after trying -- a faithful special case is usually possible.",
                    {
                        "type": "object",
                        "properties": {"reason": _STR},
                        "required": ["reason"],
                    },
                    self._decline,
                )
            )
            if self.cfg.claude_code:
                extra.append(
                    Tool(
                        "request_escalation",
                        "End this call without submitting and hand the entry up to Claude "
                        "Code, a stronger model: it can be stated faithfully, but not by "
                        "you -- it needs a definition you cannot write faithfully, a "
                        "setting Mathlib does not have, or a reading of the paper you are "
                        "not sure of. Say what you tried and where it got stuck. Prefer "
                        "this to a statement you are not sure is faithful.",
                        {
                            "type": "object",
                            "properties": {"why": _STR, "tried": _STR},
                            "required": ["why"],
                        },
                        self._escalate,
                    )
                )
        if self._scoring() and not self._stating():
            extra.append(
                Tool(
                    "pitch_questions",
                    "Pitch candidate `original` questions in words, before formalizing "
                    "any of them. A referee scores them blind against each other and "
                    "against what this topic holds; only the approved ones may then be "
                    "formalized and submitted. You get the scores and the critique back "
                    "and can pitch revised or new candidates while slots remain.",
                    {
                        "type": "object",
                        "properties": {
                            "questions": {"type": "array", "items": PITCH_SCHEMA, "minItems": 1},
                        },
                        "required": ["questions"],
                    },
                    self._pitch,
                )
            )
        return self._pitch_reminders([
            *extra,
            *retrieval_tools(self.retrieval),
            *literature_tools(self.corpus, allow_fetch=self.cfg.papers_fetch),
            lean_check_tool(self.kb.env),
            check_statement_tool(self.kb.env),
            *self._memory_tools(),
            Tool(
                "record_counterexample",
                "Record that a conjecture you considered is FALSE, with a Lean proof. "
                "Give the conjecture's signature as you would have submitted it; its "
                "negation `¬ (∀ <binders>, <conclusion>)` is built for you, and you "
                "supply only the proof body (e.g. `:= by intro h; have := h 3; "
                "revert this; decide`). Verified, it goes into memory as disproved, "
                "with the counterexample, and nobody proposes that conjecture again. "
                "A false conjecture that stays unrecorded will be proposed again.",
                {
                    "type": "object",
                    "properties": {
                        "statement": {**_STR, "description": "the conjecture, `theorem name ... : ...`"},
                        "informal": _STR,
                        "refutation": {**_STR, "description": "proof body of the negation"},
                        "counterexample": {**_STR, "description": "the instance, in words"},
                    },
                    "required": ["statement", "refutation", "counterexample"],
                },
                self._counterexample,
            ),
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
        ])

    # Tools that do not move a pitch forward; past the pitch point, each of
    # their results carries a reminder. The prompt asking for an early pitch
    # was not enough: a cheap model surveyed for 37 of 48 turns.
    _PITCH_EXEMPT = ("pitch_questions", "submit_statements", "record_counterexample",
                     "report_unformalizable", "request_escalation", "experiment",
                     "check_statement")

    # Tool calls past the pitch point during which survey tools still answer,
    # with the reminder; after that they are closed until the pitch. Reminders
    # alone moved the pitch only from turn 38 to turn 33.
    PITCH_GRACE = 6

    def _pitch_reminders(self, tools: list[Tool]) -> list[Tool]:
        if not self._scoring() or self._stating():
            return tools
        due = max(8, self.cfg.proposer_max_turns // 3)

        def wrap(t: Tool) -> Tool:
            def fn(a: dict, _inner=t.fn) -> ToolOutcome:
                pitched = any(n == "pitch_questions" for n, _ in self.tool_calls)
                if not pitched and len(self.tool_calls) > due + self.PITCH_GRACE:
                    return ToolOutcome(
                        f"[pitch] Survey tools are closed until you pitch: call "
                        f"`pitch_questions` with your best {self.cfg.question_candidates} "
                        f"candidates now. They reopen as soon as you have.", is_error=True)
                out = _inner(a)
                if not pitched and len(self.tool_calls) > due:
                    out.content = (
                        f"{out.content}\n\n[pitch] {len(self.tool_calls)} tool calls and no "
                        f"pitch yet. Call `pitch_questions` now with your best "
                        f"{self.cfg.question_candidates} candidates; look up details for the "
                        f"formalization after they are approved.")
                return out
            return Tool(t.name, t.description, t.schema, fn)

        return [t if t.name in self._PITCH_EXEMPT else wrap(t) for t in tools]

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
            # Both directions, or the log says `faithful` next to a node the
            # check rejected -- the English can agree while the Lean does not.
            verdict=result.verdict,
            lean_verdict=result.lean_verdict,
            accepted=result.ok,
            vacuous=result.vacuous,
            english_ambiguous=result.english_ambiguous,
            round=result.rounds,
            reading=result.reading[:800],
            formalization=result.formalization[:800],
            issues=result.issues,
            lean_issues=result.lean_issues,
        )
        if result.verdict == "error":
            return result, ""  # inserted, flagged for triage
        if result.ok:
            return result, ""
        self._rounds[name] = used + 1
        left = budget - self._rounds[name]
        self._record_round_trip(it, kind, result, last=left <= 0)
        tail = (
            f"\n  You have {left} more round(s) for this declaration."
            if left > 0
            else "\n  That was your last round for this declaration; it will not "
            "be accepted again in this call."
        )
        return result, result.report() + tail

    def _record_round_trip(self, it: dict, kind: str, result: RoundTripResult,
                           last: bool) -> None:
        """A formalization the round trip refused goes into memory, every round.

        Not a verdict on the mathematics -- the next round may fix it -- but
        the first-hand record of what the Lean said against what was meant.
        """
        memory = self.memory
        if memory is None:
            return
        statement = it.get("statement", "")
        try:
            memory.record_attempt(
                kind="roundtrip", outcome="vacuous" if result.vacuous else "mismatch",
                name=it.get("name", ""),
                fingerprint=statement_fingerprint(kind, statement) if statement else "",
                agent=self.name, approach=it.get("informal", ""),
                error_excerpt=result.report(),
                meta={"topic": self._topic, "statement": statement, "last_round": last,
                      **result.to_meta()},
            )
        except Exception as e:
            self.log(f"proposer: could not record round trip of {it.get('name')}: {e}")

    # Searching Mathlib and searching the knowledge base answer different
    # questions -- "does the library already have this?" and "did we already
    # define it last week?" -- and a new concept needs both answered.
    _MATHLIB_SEARCH = ("mathlib_find_decl", "mathlib_grep", "mathlib_ls")
    _KB_SEARCH = ("kb_search", "kb_show")

    def _unsearched(self) -> list[str]:
        """Which kinds of prior-art search this call has not actually run."""
        used = {name for name, _ in self.tool_calls}
        missing = []
        if not used & set(self._MATHLIB_SEARCH):
            missing.append("mathlib_find_decl / mathlib_grep")
        if not used & set(self._KB_SEARCH):
            missing.append("kb_search")
        return missing

    def _vocabulary_refusal(self, it: dict) -> str:
        """Do not *reinvent* a concept. Inventing a genuinely new one is fine.

        A field grows by naming things nobody had named, so a system that may
        never introduce a concept is a system that can only transcribe. What it
        must never do is introduce a concept that already exists under another
        name: that cuts the statement off from every lemma the library proves
        about the real one, and leaves a reader unable to connect it to anything
        they know.

        The two cases are told apart by looking, so looking is what is enforced.
        A cited concept is accepted on the citation. An original one is accepted
        on evidence that the search was actually made -- both the library and
        this knowledge base -- and on the account of what that search turned up.
        Whether the concept is *really* new is a judgement, and it is the
        Manager's at triage; what can be checked here is that the question was
        asked at all.
        """
        if it.get("kind") not in DEFINITION_KINDS:
            return ""
        prov = (it.get("provenance") or "").strip()
        kind = it.get("kind")

        if prov == "literature":
            if (it.get("source") or "").strip():
                return ""
            return (
                f"this {kind} claims provenance 'literature' but cites no source. "
                f"Name the reference that defines the concept, or mark it "
                f"'original' and say in `prior_art` what you searched for."
            )

        if prov == "original":
            if not (it.get("prior_art") or "").strip():
                return (
                    f"a new concept is allowed, but this {kind} has no `prior_art`. "
                    f"Say what you searched for before concluding it does not "
                    f"already exist -- which Mathlib names, which knowledge-base "
                    f"queries -- and why what you found does not fit. A concept "
                    f"reinvented under a new name is cut off from every lemma the "
                    f"library proves about the real one."
                )
            missing = self._unsearched()
            if missing:
                return (
                    f"this {kind} introduces a new concept, but you have not "
                    f"searched for an existing one in this call: no "
                    f"{' or '.join(missing)} call was made. Search first. If it "
                    f"turns out Mathlib or this knowledge base already has the "
                    f"concept, use theirs and cite it; if it genuinely does not, "
                    f"resubmit with `prior_art` recording what you looked for."
                )
            return ""

        return (
            f"a {kind} introduces a concept, so its provenance must be "
            f"'literature' (a source defines it -- cite the source) or 'original' "
            f"(nobody has studied it -- record the search in `prior_art`). "
            f"'{prov or '(none)'}' says neither."
        )

    @staticmethod
    def _name_refusal(it: dict) -> str:
        """The name has to be worth what it promises.

        Researchers browse a knowledge base by name, so a name is a claim about
        content. `p_subset_np_inter_conp` over `(P NP : Language α → Prop)` reads
        as a theorem about P and NP; it is really a schematic fact about any two
        predicates, with `NP` quantified away. Nothing else catches this: the
        Lean is correct, the informal text can be perfectly honest about the
        hypotheses, and the round trip compares those two and finds them
        agreeing. The mismatch is between the name and both of them.
        """
        name = (it.get("name") or "").strip()
        over = name_overreach(name, it.get("statement", ""))
        if not over:
            return ""
        shadowed = ", ".join(sorted(set(over)))
        return (
            f"`{name}` names {shadowed}, but {shadowed} is a variable this "
            f"statement quantifies over, not a fixed object it is about -- so the "
            f"name promises a specificity the statement does not have, and anyone "
            f"reading the index would be misled. Either name it for what it "
            f"actually says (the schematic form: what property of an arbitrary "
            f"class or object is being proved?), or state it about the real "
            f"{shadowed}, once something here defines it."
        )

    def _covered(self, topic: str) -> bool:
        store = self.kb_store or self.store
        try:
            row = next((r for r in store.coverage() if r["name"] == topic), None)
        except Exception:
            return False
        return bool(row) and row["deficit"] == 0

    def _entry_history(self, ref: str) -> str:
        """The entry's record, for a retry: why it was given up, by whom."""
        text = self.memory.entry_history(ref) if self.memory is not None else ""
        return f"\n{text}A route already tried needs a reason it will go differently now.\n" if text else ""

    def _memory_tools(self) -> list[Tool]:
        memory = self.memory
        if memory is None:
            return []
        return [
            memory_search_tool(memory),
            *memory_ask_tools(self, topic=self._topic),
            experiment_tool(memory, self.kb.env, agent=self.name,
                            topic=self._topic),
            *filter(None, [compute_tool(memory, self.cfg, agent=self.name,
                                        topic=self._topic,
                                        max_runs=self.cfg.compute_max_runs_proposer)]),
        ]

    def _counterexample(self, a: dict) -> ToolOutcome:
        statement = (a.get("statement") or "").strip()
        try:
            prefix, prop = negation_prop(statement)
        except ValueError as e:
            return ToolOutcome(f"Cannot read the conjecture's signature: {e}", is_error=True)
        proof = (a.get("refutation") or "").strip()
        if not proof.startswith((":=", "|")):
            proof = ":= " + proof
        probe = "_aftd_counterexample"
        src = f"{prefix + chr(10) if prefix else ''}theorem {probe} : {prop} {proof}"
        res = self.kb.env.elaborate(src, check_axioms=[probe])
        if not (res.verified and probe in res.axioms):
            return ToolOutcome(
                "The refutation does not verify, so nothing is recorded:\n" + res.report(),
                is_error=True,
            )
        fp = self.kb.memory.record_verdict(
            verdict="disproved",
            evidence=f"counterexample: {a.get('counterexample', '')}; Lean proof of "
            f"`{prop}` {proof}",
            kind="theorem", statement=statement, informal=a.get("informal", ""),
            topic=self._topic,
        )
        self.kb.memory.record_attempt(
            kind="experiment", outcome="disproved", fingerprint=fp, agent=self.name,
            channel="counterexample", approach=a.get("counterexample", ""),
            meta={"code": src[:8000], "topic": self._topic},
        )
        return ToolOutcome(
            f"Recorded as disproved (fingerprint {fp}); Lean checked the refutation. "
            f"If the refutation is itself worth having -- a sharp counterexample to "
            f"something people might believe -- submit it as a theorem too."
        )


    def _last_attempt_id(self) -> int:
        memory = self.memory
        return memory.last_attempt_id() if memory is not None else 0

    def _experiments_cited(self, it: dict) -> tuple[list[dict], str]:
        """The experiment runs a pitch cites, or why the citation does not stand."""
        ids = it.get("evidence_ids") or []
        try:
            ids = [int(x) for x in ids]
        except (TypeError, ValueError):
            return [], "`evidence_ids` are the integer ids `experiment` returned"
        memory = self.memory
        if memory is None:
            return [], ""
        runs, bad = [], []
        for aid in ids:
            row = memory.attempt(aid)
            if (row is None or row["kind"] != "experiment" or row["agent"] != self.name
                    or aid <= self._experiment_floor):
                bad.append(str(aid))
            elif row["outcome"] != "ok":
                bad.append(f"{aid} (it did not elaborate)")
            else:
                runs.append(row)
        if bad:
            return [], (f"`evidence_ids` {', '.join(bad)} are not experiments you ran "
                        f"successfully in this call")
        return runs, ""

    def _evidence_refusal(self, it: dict) -> str:
        """Compute before conjecturing: a pitch rests on experiments, or says why it cannot."""
        if (it.get("pattern") or "").strip() not in PATTERNS:
            return ("name the `pattern` the question follows: "
                    + ", ".join(f"`{k}`" for k in PATTERNS))
        runs, why = self._experiments_cited(it)
        if why:
            return why
        if not runs and not (it.get("no_computation") or "").strip():
            return ("no computation behind it: run `compute` or `experiment` on the small "
                    "cases and cite the runs in `evidence_ids`, or say in `no_computation` "
                    "why the question has none")
        return ""

    def _memory_refusal(self, it: dict) -> str:
        """Close to something that already failed here? Then say how it differs.

        Exact repeats are refused at the write path; this is the near miss --
        a statement worded like one memory has a verdict on, submitted without
        a word about what is different this time.
        """
        memory = self.memory
        if memory is None:
            return ""
        near = memory.near(
            f"{it.get('informal', '')} {it.get('statement', '')}",
            topic=it.get("topic") or self._topic, limit=3, min_similarity=NEAR_FAILURE,
        )
        if not near:
            return ""
        avoids = (it.get("avoids") or "").strip()
        names = {n for _, row in near for n in row["names"]} | {row["fingerprint"] for _, row in near}
        if avoids and any(n in avoids for n in names):
            return ""
        listing = "; ".join(
            f"`{'/'.join(row['names'][:2]) or row['fingerprint']}` [{row['verdict']}]: "
            f"{row['evidence'][:200]}" for _, row in near
        )
        return (
            f"this is close to statements that already failed here -- {listing}. "
            f"If it is different, say so in `avoids`: name the failed statement and "
            f"what is different now. Otherwise drop it."
        )

    def _escalate(self, a: dict) -> ToolOutcome:
        self._escalated = {"why": (a.get("why") or "").strip() or "(no reason given)",
                           "tried": (a.get("tried") or "").strip()}
        return ToolOutcome("Handed up to Claude Code.", done=True,
                           result={"escalated": self._escalated})

    def _decline(self, a: dict) -> ToolOutcome:
        self._declined = (a.get("reason") or "").strip() or "(no reason given)"
        return ToolOutcome("Recorded.", done=True, result={"declined": self._declined})

    def _stating(self) -> bool:
        """Whether this call states one list entry or paper result (no pitching)."""
        return self._formalizing is not None or self._result is not None

    def _paper_result(self, it: dict):
        ref = (it.get("paper_result") or "").strip()
        if not ref or self._result is None or ref.upper() != self._result.ref:
            return None
        return self._result

    def _open_problem(self, it: dict):
        ref = (it.get("open_problem") or "").strip()
        if not ref or self.problems is None:
            return None
        return self.problems.get(ref)

    def _open_problem_refusal(self, it: dict) -> str:
        """A link to the open-problem list has to point at a live entry."""
        ref = (it.get("open_problem") or "").strip()
        if not ref:
            return ""
        if self.problems is None:
            return "there is no open-problem list in this run; drop `open_problem`"
        p = self.problems.get(ref)
        if p is None:
            return f"`open_problem` {ref!r} is not on the list"
        status = self.problems.effective_status(p)
        if status in ("dropped", "reported_solved", "settled_in_lean"):
            return f"{p.ref} is {status.replace('_', ' ')}; it is not a target any more"
        if it.get("kind") != "theorem":
            return (
                "`open_problem` marks the theorem that states the problem (or part "
                "of it); the definitions it needs are submitted without it"
            )
        return ""

    # ------------------------------------------------------- choosing by score
    def _scoring(self) -> bool:
        return self.referee is not None and bool(self.cfg.question_scoring)

    def _candidate(self, it: dict, m: dict) -> dict[str, Any]:
        """What the Referee sees of one pitch -- not the Proposer's self-assessment."""
        c = {k: it.get(k, "") for k in ("name", "informal", "rationale", "source", "plan",
                                        "evidence", "pattern", "no_computation")}
        c.update({k: m.get(k, "") for k in ("axis", "baseline", "delta", "axis_check")})
        runs, _ = self._experiments_cited(it)
        c["experiments"] = [{"question": r["approach"], "code": r["meta"].get("code", ""),
                             "output": r["meta"].get("output", ""),
                             "language": r["meta"].get("language", "lean")} for r in runs[:3]]
        store = self.kb_store
        base = store.by_name(c["baseline"]) if store is not None and c["baseline"] else None
        if base is not None:
            c["baseline_statement"] = base.statement
        return c

    def _referee_context(self) -> str:
        parts = []
        if self._existing:
            parts.append(f"## What this topic already holds (proved)\n{self._existing[:8000]}")
        memory = self.memory
        if memory is not None:
            failed = memory.topic_failures_text(self._topic, limit=self.cfg.memory_in_prompt)
            if failed:
                parts.append(f"## Tried in this topic and lost\n{failed}")
            prior = memory.search_attempts(topic=self._topic, kinds=("question",), limit=10)
            if prior:
                parts.append("## Questions reviewed in this topic before (outcome, score, critique)\n"
                             + "\n".join(memory.attempt_line(q) for q in prior))
        return "\n\n".join(parts)

    def _record_question(self, it: dict, m: dict, review: Review, outcome: str,
                         node=None) -> None:
        """Every scored question goes into memory, kept or not, with its review."""
        memory = self.memory
        if memory is None:
            return
        kind, statement = it.get("kind", "theorem"), it.get("statement", "")
        try:
            memory.record_attempt(
                kind="question", outcome=outcome, node=node, name=it.get("name", ""),
                fingerprint="" if node is not None or not statement
                else statement_fingerprint(kind, statement),
                agent="referee", model=getattr(self.referee.spec, "model", ""),
                approach=review.comment,
                meta={"topic": self._topic, "statement": statement,
                      "informal": it.get("informal", ""),
                      "pattern": it.get("pattern", ""),
                      "evidence_ids": it.get("evidence_ids") or [],
                      **{k: m[k] for k in ("axis", "baseline", "delta") if m.get(k)},
                      **review.to_meta()},
            )
        except Exception as e:
            self.log(f"proposer: could not record question {it.get('name')}: {e}")

    def _pitch(self, a: dict) -> ToolOutcome:
        """Score pitched questions before any is formalized; approve the best."""
        rejected: list[tuple[str, str]] = []
        passed: list[tuple[dict, dict]] = []
        store = self.kb_store
        for it in a.get("questions") or []:
            it = {**it, "kind": "theorem", "provenance": "original"}
            name = (it.get("name") or "").strip()
            if not name or not (it.get("informal") or "").strip():
                rejected.append((name or "?", "a pitch needs a `name` and the question in `informal`"))
                continue
            if name in self._kept:
                rejected.append((name, "already approved: formalize it and submit it"))
                continue
            if name in self._dead:
                rejected.append((name, f"approved earlier, then refused once formalized: "
                                       f"{self._dead[name]}"))
                continue
            if store is not None and store.by_name(name) is not None:
                rejected.append((name, f"`{name}` is taken in the knowledge base; pick another name"))
                continue
            m = {"provenance": "original"}
            why = ""
            if store is not None:
                why, _ = check_pitch(self.kb, item=it, meta=m)
            why = why or self._evidence_refusal(it) or self._memory_refusal(it)
            if why:
                rejected.append((name, why))
                continue
            passed.append((it, m))
        board, refused = self._choose(passed)
        rejected += refused
        if self._pitch_only and self._kept:
            return self._to_review(board)
        lines = []
        if rejected:
            lines.append(f"Not approved {len(rejected)}:")
            lines += [f"  {n}: {why}" for n, why in rejected]
        if board:
            lines.append(board)
        done = False
        if self._kept:
            lines.append(
                f"Approved so far: {', '.join(self._kept)}. Formalize exactly these -- the "
                f"question as pitched, wording sharpened if needed but not changed -- with "
                f"`check_statement`, and submit them (with the lemmas beneath them) through "
                f"`submit_statements`, using the same names. Do not formalize the others.")
        elif self._score_rounds >= self.cfg.question_score_rounds:
            known = [n for n, (_, r) in self._reviewed.items() if r.known_theorem]
            lines.append("No question was approved and the scoring budget of this call is "
                         "spent. The reviews are recorded in memory for the next call.")
            if known:
                lines.append(
                    f"The referee identified known theorems: {', '.join(known)}. Formalize "
                    f"them as `literature`, citing the source it gave, and submit them.")
            # A covered topic has nothing else to do in this call -- unless a
            # known theorem turned up, which is worth having as literature.
            done = self._need_original and not known
        else:
            lines.append("Nothing approved yet. Revise along the critique, or pitch better "
                         "candidates.")
        return ToolOutcome("\n".join(lines), done=done,
                           result={"approved": list(self._kept), "accepted": self._accepted})

    def _to_review(self, board: str) -> ToolOutcome:
        """Record the approved questions for review, and end the call."""
        cands = Candidates(self.store)
        refs = []
        for name, review in self._kept.items():
            it, m = self._kept_items[name]
            meta = {**{k: v for k, v in m.items() if v},
                    **{k: it[k] for k in ("rationale", "evidence", "evidence_ids", "pattern")
                       if it.get(k)}, "review": review.to_meta()}
            refs.append(cands.add(name=name, topic=self._topic,
                                  question=(it.get("informal") or "").strip(), meta=meta).ref)
            self._record_question(it, m, review, "to_review")
        self._inserted.update(self._kept)
        return ToolOutcome(f"{board}\nRecorded for review: {', '.join(refs)}. This call is done.",
                           done=True, result={"candidates": refs, "accepted": self._accepted})

    def _choose(self, passed: list[tuple[dict, dict]]) -> tuple[str, list[tuple[str, str]]]:
        """Score pitched questions together; approve the best into the call's slots.

        Returns the score board and the (name, reason) of those not approved.
        One pitched again unchanged keeps its score. The Referee failing to run
        approves nothing: the questions may be pitched again.
        """
        refused: list[tuple[str, str]] = []
        if not passed:
            return "", refused
        keep, floor = self.cfg.question_keep, self.cfg.question_min_score
        slots = keep - len(self._kept)
        if slots <= 0:
            return "", [(it.get("name", "?"), f"this call already has {len(self._kept)} approved "
                         f"question(s) ({', '.join(self._kept)}); formalize those instead")
                        for it, _ in passed]

        def key(it: dict) -> str:
            return " ".join((it.get("informal") or "").split())

        to_score = [(it, m) for it, m in passed
                    if self._reviewed.get(it.get("name"), ("", None))[0] != key(it)]
        scored_now: set[str] = set()
        if to_score and self._score_rounds >= self.cfg.question_score_rounds:
            refused += [(it.get("name", "?"), "not scored: the scoring budget of this call is spent")
                        for it, _ in to_score]
            names = {n for n, _ in refused}
            passed = [(it, m) for it, m in passed if it.get("name") not in names]
        elif to_score:
            self._score_rounds += 1
            reviews = self.referee.score(
                topic=self._topic, candidates=[self._candidate(it, m) for it, m in to_score],
                context=self._referee_context(),
            )
            if all(r.error for r in reviews):
                # Fails closed: an unscored question is not an approved one.
                # On 10-12/13 a failing Referee let five textbook statements
                # through, one of them a re-pitch of a question vetoed the day
                # before.
                refused += [(it.get("name", "?"), f"the referee could not run "
                             f"({reviews[0].error}); not approved unscored -- pitch it again")
                            for it, _ in to_score]
                self.store.log("referee", "unavailable", None, topic=self._topic,
                               error=reviews[0].error, pitched=len(to_score))
                return (f"Referee unavailable ({reviews[0].error}): nothing is approved "
                        f"unscored."), refused
            for (it, m), r in zip(to_score, reviews):
                if r.error:
                    continue
                self._reviewed[it.get("name")] = (key(it), r)
                scored_now.add(r.name)
                self.store.log("referee", "review", None, name=r.name, topic=self._topic,
                               **r.to_meta())

        pool = [(it, m, self._reviewed[it.get("name")][1]) for it, m in passed
                if it.get("name") in self._reviewed]
        refused += [(it.get("name", "?"), "the referee did not review it; pitch it again")
                    for it, _ in passed if it.get("name") not in self._reviewed]
        ranked = rank([r for _, _, r in pool],
                      baselines={it.get("name"): m.get("baseline", "") for it, m, _ in pool})
        by_name = {it.get("name"): (it, m) for it, m, _ in pool}
        chosen = [r.name for r in ranked if r.score >= floor and not r.veto][:slots]
        lines = [f"Referee scores, blind (sig/nov/dep/tra, 1-5, combined by weighted "
                 f"geometric mean; a 1 anywhere vetoes): the best {slots} at {floor:.1f} "
                 f"or above are approved."]
        for i, r in enumerate(ranked, 1):
            mark = "APPROVED" if r.name in chosen else (
                "vetoed" if r.veto else "below the bar" if r.score < floor else "outranked")
            lines.append(f"  {i}. [{mark}] {r.line()}")
        for r in ranked:
            it, m = by_name[r.name]
            if r.name in chosen:
                self._kept[r.name] = r
                self._kept_items[r.name] = (it, m)
                continue
            outcome = ("vetoed" if r.veto else "below_bar" if r.score < floor
                       else "outranked")
            if r.name in scored_now:
                self._record_question(it, m, r, outcome)
        return "\n".join(lines), refused

    def _approval_refusal(self, it: dict) -> str:
        """An original question is formalized only once approved, and as approved.

        The approved axis fields replace whatever the submission says, so the
        Lean probe checks the relation the referee scored.
        """
        name = (it.get("name") or "").strip()
        pitch = self._kept_items.get(name)
        if pitch is None:
            if name in self._reviewed:
                r = self._reviewed[name][1]
                return (f"`{name}` was pitched but not approved ({r.score:.2f}: {r.comment}); "
                        f"it is not formalized")
            return ("an `original` question is pitched and scored before it is formalized: "
                    "call `pitch_questions` with it first")
        pitched, _ = pitch
        for k in ("axis", "baseline", "delta"):
            it[k] = pitched.get(k, "")
        informal = it.get("informal") or ""
        if _overlap(informal, pitched.get("informal", "")) < QUESTION_DRIFT:
            return (f"this is not the question that was approved as `{name}`. Formalize the "
                    f"pitched question -- \"{pitched.get('informal', '').strip()[:300]}\" -- "
                    f"sharpening the wording if needed, or pitch the new one.")
        return ""

    def _submit(self, a: dict) -> ToolOutcome:
        items = _dependency_order(a.get("statements") or [])
        topic = self._topic
        accepted, rejected = [], []
        refused: set[str] = set()
        unapproved: set[str] = set()  # original questions that were not approved
        # 1. The gates that cost nothing, on every item.
        passed: list[tuple[dict, dict]] = []
        for it in items:
            # A statement built on one refused in this batch cannot be inserted,
            # so do not spend a round trip finding that out.
            why = _refused_dependencies(it, refused)
            if why:
                refused.add(it.get("name", "?"))
                rejected.append((it.get("name", "?"), why))
                continue
            # Both are structural, cost nothing, and are checked before any
            # model call: there is no point round-tripping a statement that is
            # going to be sent back anyway.
            structural = (
                self._vocabulary_refusal(it)
                or self._name_refusal(it)
                or self._open_problem_refusal(it)
                or self._memory_refusal(it)
            )
            if structural:
                refused.add(it.get("name", "?"))
                rejected.append((it.get("name", "?"), structural))
                continue
            axis_meta = {"provenance": (it.get("provenance") or "").strip()}
            if it.get("open_problem"):
                axis_meta["open_problem_id"] = it["open_problem"]
            if self._scoring() and needs_axis(it.get("kind", "theorem"), axis_meta):
                why = self._approval_refusal(it)
                if why:
                    refused.add(it.get("name", "?"))
                    unapproved.add(it.get("name", "?"))
                    rejected.append((it.get("name", "?"), why))
                    continue
            if self.kb_store is not None:
                why = check_axis(self.kb, name=it.get("name", ""), kind=it.get("kind", "theorem"),
                                 statement=it.get("statement", ""), item=it, meta=axis_meta)
                if why:
                    refused.add(it.get("name", "?"))
                    rejected.append((it.get("name", "?"), why))
                    continue
            passed.append((it, axis_meta))

        # 2. A step toward questions that were not approved serves nothing.
        needed_by: dict[str, list[str]] = {}
        for it in items:
            for d in it.get("depends_on") or []:
                needed_by.setdefault(d, []).append(it.get("name", "?"))
        # Users come after what they use, so walking backwards settles chains.
        dropped = set(unapproved)
        for it in reversed(items):
            users = needed_by.get(it.get("name", "?")) or []
            if users and all(u in dropped for u in users):
                dropped.add(it.get("name", "?"))

        # 3. The round trip and the insert, for what is left.
        for it, axis_meta in passed:
            name = it.get("name", "?")
            if name in refused:
                continue
            why = _refused_dependencies(it, refused)
            if why:
                refused.add(name)
                rejected.append((name, why))
                continue
            if name in dropped:
                refused.add(name)
                rejected.append((name, f"dropped with {', '.join(needed_by.get(name) or [])}: "
                                 f"it was a step toward what was not approved"))
                continue
            rt, refusal = self._round_trip(it)
            if refusal:
                refused.add(name)
                rejected.append((name, refusal))
                continue
            meta = {
                "difficulty": it.get("difficulty", "medium"),
                "proposer_notes": a.get("notes", ""),
                "provenance": (it.get("provenance") or "").strip(),
                "source": (it.get("source") or "").strip(),
            }
            if it.get("rationale"):
                meta["rationale"] = it["rationale"].strip()
            if it.get("prior_art"):
                meta["prior_art"] = it["prior_art"].strip()
            if it.get("plan"):
                meta["plan"] = it["plan"]
            if it.get("avoids"):
                meta["avoids"] = it["avoids"].strip()
            for k in ("axis", "baseline", "delta", "axis_check"):
                if axis_meta.get(k):
                    meta[k] = axis_meta[k]
            review = self._kept.get(name)
            if review is not None:
                meta["review"] = review.to_meta()
                pitched = self._kept_items[name][0].get("informal", "").strip()
                if pitched != (it.get("informal") or "").strip():
                    meta["question"] = pitched  # as scored, before formalization
            if self._daily:
                meta["daily"] = self._daily
            result = self._paper_result(it)
            if result is not None:
                meta["paper_result"] = result.ref
                meta.setdefault("plan", f"Follow the paper's proof ({result.source} "
                                        f"{result.location}): {result.proof_sketch}")
            problem = self._open_problem(it)
            role = it.get("open_problem_role") or "statement"
            if problem is not None:
                meta["open_problem_id"] = problem.id
                meta["open_problem_role"] = role
                if role in ("statement", "negation"):
                    # The node *is* the open question (or its refutation): it is
                    # parked rather than rejected when out of reach, and gets the
                    # decomposition budget the Manager gives open problems.
                    meta["open_problem"] = True
                    meta.setdefault("max_decompositions", 6)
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
                if meta.get("axis"):
                    self._got_original = True
                if review is not None:
                    self._inserted.add(name)
                    self._record_question(it, axis_meta, review, "kept", node=res.node)
                if problem is not None and self.problems is not None:
                    self.problems.link(problem.id, res.node.name, role)
                if result is not None:
                    PaperResults(self.store).link(result.id, res.node.name)
            else:
                refused.add(name)
                if review is not None:
                    # Refused by the knowledge base (trivial, a duplicate, a
                    # memory verdict): nothing to fix, so the slot is free again,
                    # and the question is not pitched again in this call.
                    self._kept.pop(name, None)
                    self._kept_items.pop(name, None)
                    self._dead[name] = res.reason
                    self._record_question(it, axis_meta, review, "refused_formalized")
                rejected.append((name, res.reason))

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
        # Everything this call has inserted, not just this submission: a call
        # that saves part of a batch and ends on its budget still added it.
        self._accepted += [
            {
                "id": n.id,
                "name": n.name,
                "status": n.status,
                "roundtrip": rt.verdict if rt else "off",
            }
            for n, rt in accepted
        ]
        done = bool(accepted)
        target = self._formalizing
        if done and target is not None and rejected and self.problems is not None:
            # Formalizing a problem is not done while the problem itself is
            # missing: what was accepted is saved, and the refused statements
            # -- the main one among them -- get their next round in this call.
            fresh = self.problems.get(target.id)
            if fresh is not None and not self.problems.has_statement(fresh):
                done = False
                lines.append(
                    f"The accepted declarations are saved. {target.ref} itself is "
                    f"not in the knowledge base yet: fix the refused statements and "
                    f"resubmit only those (the main one first)."
                )
        res_target = self._result
        if done and res_target is not None and rejected:
            fresh = PaperResults(self.store).get(res_target.id)
            if fresh is not None and not fresh.node:
                done = False
                lines.append(
                    f"The accepted declarations are saved. {res_target.ref} itself is "
                    f"not in the knowledge base yet: fix the refused statements and "
                    f"resubmit only those (the main one first).")
        # With no question approved and no scoring left, insisting on one would
        # only burn the rest of the call.
        scoring_spent = (self._scoring() and not self._kept
                         and self._score_rounds >= self.cfg.question_score_rounds)
        if done and self._need_original and not self._got_original and not scoring_spent:
            # A covered topic gains nothing from more transcription. Without
            # this, a cheap model fills every batch with textbook statements:
            # the prompt asking for one original question was not enough.
            done = False
            lines.append(
                "The accepted declarations are saved. This topic has met its coverage "
                "target, so the call is not done until it contains at least one "
                "`original` question: a result proved here (or in the sources) moved "
                "along one axis, with `baseline`, `axis` and `delta`. "
                + ("Formalize and submit the approved one(s) now." if self._kept else
                   "Pitch candidates with `pitch_questions`." if self._scoring() else
                   "Submit it now.")
            )
        return ToolOutcome(
            "\n".join(lines),
            done=done,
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
        open_problems: str = "",
        paper_results: str = "",
        pitch_only: bool = False,
    ) -> AgentRun:
        self._topic = topic
        self._pitch_only = pitch_only and self._scoring()
        self._experiment_floor = self._last_attempt_id()
        self._rounds = {}
        self._got_original = False
        self._kept, self._reviewed, self._score_rounds = {}, {}, 0
        self._kept_items, self._inserted, self._dead = {}, set(), {}
        self._existing = existing
        self._accepted = []
        self._need_original = self.cfg.require_original_when_covered and self._covered(topic)
        memory = self.memory
        failed = memory.topic_failures_text(
            topic, focus=f"{frontier}\n{existing}", limit=self.cfg.memory_in_prompt
        ) if memory else ""
        experiments = (memory.search_attempts(topic=topic, kinds=("experiment",), limit=5)
                       if memory else [])
        reviewed = (memory.search_attempts(topic=topic, kinds=("question",), limit=8)
                    if memory and self._scoring() else [])
        mismatched = (memory.search_attempts(topic=topic, kinds=("roundtrip",), limit=5)
                      if memory else [])
        memory_block = ""
        if failed or experiments or reviewed or mismatched:
            memory_block = "\n### From memory: what this topic already tried\n"
            if failed:
                memory_block += (
                    "Statements tried here that did not survive, with the reason. "
                    "The same statement under any name is refused mechanically; one "
                    "close to these needs `avoids`, saying what is different now.\n"
                    f"{failed}\n"
                )
            if experiments:
                memory_block += "\nRecent experiments here (first-hand results):\n" + "\n".join(
                    memory.attempt_line(a) for a in experiments) + "\n"
            if reviewed:
                memory_block += (
                    "\nQuestions the referee scored here before, with its critique -- "
                    "learn what it rewards, and do not resubmit the weak ones:\n"
                    + "\n".join(memory.attempt_line(q) for q in reviewed) + "\n")
            if mismatched:
                memory_block += (
                    "\nFormalizations the round trip refused here -- what the Lean "
                    "said against what was meant:\n"
                    + "\n".join(memory.attempt_line(r) for r in mismatched) + "\n")
            memory_block += "`memory_search` has the rest.\n"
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
        problems_block = (
            f"""
### Open problems on the list for this topic
Found in recent papers during your daily reading (`stated`: the paper poses it;
`proposed`: you raised it from what the paper proves).
{open_problems}

When one of these can be stated faithfully with what Mathlib and the knowledge
base provide, formalizing it is worth more than another textbook lemma. Set
`open_problem` to its id and `open_problem_role` to `statement` (the problem as
posed), `negation` (its refutation, when the evidence says it is false) or
`partial` (a special case, small instances, or one direction you expect to be
provable now). Cite the paper in `source`. Nobody expects an open problem to be
proved in one go: submit the ladder of partial results beneath it in the same
batch, wired with `depends_on`.
"""
            if open_problems
            else ""
        )
        results_block = (
            f"""
### Recent theorems from papers in this topic
Proved in papers read recently (`[in Lean: name]`: formalized here already).
Their neighbourhood -- the parameters they leave out, the hypotheses they may
not need, the bounds they do not show tight -- is where new questions are.
{paper_results}
"""
            if paper_results
            else ""
        )
        skill = question_skill(self.cfg.root)
        skill_block = f"\n## How to find a question worth asking\n\n{skill}\n" if skill else ""
        prompt = f"""\
Propose {batch} new declarations for the topic **{topic}** ({topic_title}),
in the domain **{domain}** ({domain_title}).

The domain:
{domain_desc}

Scope of this topic:
{topic_desc}
{source_block}{hint_block}{problems_block}{results_block}
{guidance_block}### What this topic already contains
{existing or "(nothing yet -- this area needs its foundations first)"}

### Open statements currently waiting to be proved (do not duplicate these)
{frontier or "(none)"}
{memory_block}
### Overall coverage
{coverage}

Survey the knowledge base, memory and Mathlib, read the sources for how the
field states what you are about to formalize, {'This topic has met its coverage target: the batch must include at least one `original` question, and the call does not end without one. ' if self._need_original else ''}For every `original` theorem pick
its `baseline` from the research material above -- the open problems and the
recent theorems from papers -- wherever you can; a textbook baseline rarely
leads to a question worth asking. Move it along one `axis`, say the `delta`,
and name the `pattern` you followed (see the guide below).{self._scoring_note()} Try it on small cases with
{'`compute` (Python) or ' if computing(self.cfg) else ''}`experiment` before you state it in general (and `record_counterexample` when
it fails), type-check every statement with `check_statement`, then call
`submit_statements`. Aim for a batch that is
provable in the near term: prefer statements whose dependencies are already
proved, and when you propose something hard, propose the ladder of lemmas
beneath it in the same batch with `depends_on` wired up.

Expect the round-trip check to send some of them back. Leave yourself the turns
to fix and resubmit -- that exchange is where the formalization actually gets
right, and anything still unsubmitted when the budget runs out is discarded.
{skill_block}"""
        if self._pitch_only:
            prompt += ("\n\nThis call pitches questions for review: the ones the referee "
                       "approves are recorded for a reviewer, who decides which join the "
                       "open-problem list, and the call ends there. Do not formalize them.\n")
        try:
            run = self.run(prompt, max_turns=self.cfg.proposer_max_turns)
        finally:
            self._pitch_only = False
        if self._accepted and not (run.result or {}).get("accepted"):
            # Ended on its budget after a partial save: the count must say so.
            run.result = {**(run.result or {}), "accepted": list(self._accepted)}
        for name, review in self._kept.items():
            if name not in self._inserted and name in self._kept_items:
                # Kept on its score but never got in (the round trip sent it
                # back and the call ended): the next call should see it.
                it, m = self._kept_items[name]
                self._record_question(it, m, review, "kept_unfinished")
        return run

    def _scoring_note(self) -> str:
        if not self._scoring():
            return ""
        c, k = self.cfg.question_candidates, self.cfg.question_keep
        early = max(8, self.cfg.proposer_max_turns // 3)
        return f"""

**Original questions are chosen before they are formalized.** Pitch {c}
candidates in words with `pitch_questions` -- each precise enough to be scored
and formalized, as different from each other as you can make them (different
baselines, different patterns) -- within your first {early} turns or so: survey
enough to pitch well, not more. Compute first: a pitch cites the `compute`
(Python) or `experiment` (Lean) runs it rests on in `evidence_ids`, or says in
`no_computation` why it has no small cases, and is refused otherwise. A referee scores them blind -- significance,
novelty, depth, tractability, against what this topic already holds -- and
approves the best {k} scoring at least {self.cfg.question_min_score:.1f} of 5. It
cannot see your `interest`; it reads your `rationale`, so make the case there:
who would care, and why the baseline's proof does not already give it. A
question that follows from known results in a line or two, or that everyone in
the area knows, scores 1 on novelty, and any 1 is a veto. You get the scores
and the critique back; revise or pitch anew while slots remain. Then formalize
**only the approved questions**, under the names you pitched, and submit them
with the lemmas beneath them -- an `original` theorem that was not approved is
refused. The rest of your turns are for getting the formalization right."""

    def formalize(self, problem, *, paper_path: str = "", day: str = "",
                  topic_title: str = "", mathlib_hint: str = "") -> AgentRun:
        """Turn one entry of the open-problem list into Lean statements.

        The main statement is the problem itself (or its refutation), linked to
        the entry; beneath it, the partial results that can be settled now.
        What comes out goes through exactly the checks `propose` does -- Lean
        elaboration, the vocabulary and name rules, the round trip.
        """
        self._topic = problem.topic
        self._rounds = {}
        self._formalizing = problem
        self._daily = day
        self._declined = ""
        self._escalated: dict = {}
        self._accepted = []
        quote = f"\nThe paper's words:\n> {problem.quote}\n" if problem.quote else ""
        why = f"\nWhy it is open: {problem.rationale}\n" if problem.rationale else ""
        paper = (
            f"\nThe paper is in the corpus as `{paper_path}`: `paper_search` it with "
            f"`path_glob` set to that file for the definitions and theorems the "
            f"problem rests on, and match them exactly.\n"
            if paper_path
            else ""
        )
        hint = (
            f"\n### What already exists in Mathlib for this domain\n{mathlib_hint}\n"
            if mathlib_hint
            else ""
        )
        prompt = f"""\
Formalize **{problem.ref}** from the open-problem list in Lean, in the topic
**{problem.topic}** ({topic_title or problem.topic}).

### The problem
{problem.title}

{problem.statement}

Source: {problem.source} {problem.location} -- {problem.source_title}
Origin: {problem.origin} ({"the paper poses it" if problem.origin == "stated" else "raised from what the paper proves"})
{quote}{why}
Formalization note from the reading: {problem.formalization or "(none)"}
{paper}{hint}{self._entry_history(problem.ref)}
### What to submit
1. The **definitions** the problem needs. Reuse Mathlib's and this knowledge
   base's (`kb_search`, `mathlib_find_decl`); a new one follows the usual rules
   (`provenance` and `prior_art`, sanity lemmas).
2. The **main statement**: the problem exactly as posed, with
   `open_problem: "{problem.ref}"` and `open_problem_role: "statement"`. If the
   evidence says it is false, state the refutation instead, with role
   `negation`. Do not weaken it to make it provable -- weaker versions are
   step 3. Before you decide which, search the small cases for a
   counterexample{' with `compute`' if computing(self.cfg) else ''}: a problem a
   search refutes is settled by its negation.
3. One to four **partial results** that look provable now, each with
   `open_problem: "{problem.ref}"` and role `partial`: the smallest open cases
   (compute them first; often decidable on a computable mirror of the
   definitions -- but a degenerate case like n = 0 answers nothing), special
   cases, one direction of an equivalence, the bound the paper already
   proves restated in this setting. Wire them with `depends_on` where the
   main statement would use them.

Every statement must pass `check_statement`, and expect the round trip to
send some back. Cite the paper by its arXiv id and title in `source`. Keep
researchers' names out of names, docstrings and the English: refer to work by
arXiv id or title (terms named after people, like Nash equilibrium, are
fine).

If after a real attempt the problem cannot be stated faithfully -- not even
a special case -- call `report_unformalizable` with what is missing.
"""
        try:
            return self.run(prompt, max_turns=self.cfg.proposer_max_turns)
        finally:
            self._formalizing = None

    def formalize_result(self, result, *, paper_path: str = "", day: str = "",
                         topic_title: str = "", mathlib_hint: str = "") -> AgentRun:
        """State one result a paper proves in Lean, for the prover to prove
        along the paper's own argument (attached as the statement's plan).
        The same checks as `formalize`."""
        self._topic = result.topic
        self._rounds = {}
        self._result = result
        self._daily = day
        self._declined = ""
        self._escalated: dict = {}
        self._accepted = []
        quote = f"\nThe paper's words:\n> {result.quote}\n" if result.quote else ""
        paper = (
            f"\nThe paper is in the corpus as `{paper_path}`: `paper_search` it with "
            f"`path_glob` set to that file for the definitions the result rests on, "
            f"and match them exactly.\n" if paper_path else "")
        hint = (f"\n### What already exists in Mathlib for this domain\n{mathlib_hint}\n"
                if mathlib_hint else "")
        prompt = f"""\
State **{result.ref}**, a result the paper proves, in Lean, in the topic
**{result.topic}** ({topic_title or result.topic}).

### The result
{result.title}

{result.statement}

Source: {result.source} {result.location} -- {result.source_title}
{quote}
The paper's proof, in outline (it becomes the prover's plan):
{result.proof_sketch or "(none recorded)"}

Formalization note from the reading: {result.formalization or "(none)"}
{paper}{hint}{self._entry_history(result.ref)}
### What to submit
1. The **definitions** it needs. Reuse Mathlib's and this knowledge base's
   (`kb_search`, `mathlib_find_decl`); a new one follows the usual rules
   (`provenance` and `prior_art`, sanity lemmas).
2. The **main statement**: the result exactly as the paper states it, with
   `paper_result: "{result.ref}"` and `provenance: "literature"`. Do not
   weaken it.
3. The **lemmas** the paper's proof goes through, as separate statements the
   main one `depends_on`, when the proof has clear steps: each is a smaller
   job for the prover.

Every statement must pass `check_statement`, and expect the round trip to
send some back. Cite the paper by its arXiv id and title in `source`. Keep
researchers' names out of names, docstrings and the English.

If after a real attempt the result cannot be stated faithfully, call
`report_unformalizable` with what is missing.
"""
        try:
            return self.run(prompt, max_turns=self.cfg.proposer_max_turns)
        finally:
            self._result = None


def _refused_dependencies(it: dict, refused: set[str]) -> str:
    """Why an item cannot go in when it builds on one refused in this batch ("" if it can)."""
    gone = [d for d in it.get("depends_on") or [] if d in refused]
    if not gone:
        return ""
    return (f"depends on {', '.join(gone)}, which was refused in this batch; "
            f"resubmit after fixing it")


def _dependency_order(items: list[dict]) -> list[dict]:
    """The batch with every statement after the ones it depends on in the batch."""
    by_name = {it.get("name"): it for it in items}
    out, seen = [], set()

    def visit(it: dict, stack: set) -> None:
        name = it.get("name")
        if name in seen or name in stack:
            return
        stack.add(name)
        for d in it.get("depends_on") or []:
            if d in by_name:
                visit(by_name[d], stack)
        seen.add(name)
        out.append(it)

    for it in items:
        visit(it, set())
    return out
