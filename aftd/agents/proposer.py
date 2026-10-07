"""The Proposer: turns a topic assignment into type-checked Lean statements."""

from __future__ import annotations

from typing import Any

from ..kb import KnowledgeBase, OpenProblems
from ..kb.open_problems import LINK_ROLES
from ..kb.questions import AXES, check_axis
from ..lean import DEFINITION_KINDS, name_overreach
from ..lean.source import negation_prop
from ..search import Corpus, Retrieval
from .base import Agent, AgentRun, Tool, ToolOutcome
from .prompts import PROPOSER_SYSTEM
from .roundtrip import RoundTrip, RoundTripResult
from .tools import (
    check_statement_tool,
    compose_decl,
    experiment_tool,
    lean_check_tool,
    literature_tools,
    memory_search_tool,
    retrieval_tools,
)

# Word overlap above which a new statement counts as close to a remembered
# failure, and has to say how it differs.
NEAR_FAILURE = 0.5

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
        "open_problem_role": {
            "type": "string",
            "enum": list(LINK_ROLES),
            "description": "with `open_problem`: `statement` (the problem as posed), "
            "`negation` (its refutation, when you believe it false) or `partial` "
            "(a special case or one direction)",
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
    ):
        super().__init__(cfg, spec, llm, store, log)
        self.kb = kb
        self.problems = problems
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
        self._daily = ""
        self._declined = ""
        # How many times each name has been round-tripped in this call. The
        # back-and-forth is the point, but it has to terminate.
        self._rounds: dict[str, int] = {}

    def system_prompt(self) -> str:
        return PROPOSER_SYSTEM

    def tools(self) -> list[Tool]:
        extra = []
        if self._formalizing is not None:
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
        return [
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
        tail = (
            f"\n  You have {left} more round(s) for this declaration."
            if left > 0
            else "\n  That was your last round for this declaration; it will not "
            "be accepted again in this call."
        )
        return result, result.report() + tail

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
        store = getattr(self.kb, "store", None) or self.store
        try:
            row = next((r for r in store.coverage() if r["name"] == topic), None)
        except Exception:
            return False
        return bool(row) and row["deficit"] == 0

    def _memory_tools(self) -> list[Tool]:
        memory = getattr(self.kb, "memory", None)
        if memory is None:
            return []
        return [
            memory_search_tool(memory),
            experiment_tool(memory, self.kb.env, agent=self.name,
                            topic=getattr(self, "_topic", "")),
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

    def _memory_refusal(self, it: dict) -> str:
        """Close to something that already failed here? Then say how it differs.

        Exact repeats are refused at the write path; this is the near miss --
        a statement worded like one memory has a verdict on, submitted without
        a word about what is different this time.
        """
        memory = getattr(self.kb, "memory", None)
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

    def _decline(self, a: dict) -> ToolOutcome:
        self._declined = (a.get("reason") or "").strip() or "(no reason given)"
        return ToolOutcome("Recorded.", done=True, result={"declined": self._declined})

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

    def _submit(self, a: dict) -> ToolOutcome:
        items = _dependency_order(a.get("statements") or [])
        topic = self._topic
        accepted, rejected = [], []
        refused: set[str] = set()
        for it in items:
            # A statement built on one refused in this batch cannot be inserted,
            # so do not spend a round trip finding that out.
            gone = [d for d in it.get("depends_on") or [] if d in refused]
            if gone:
                refused.add(it.get("name", "?"))
                rejected.append((it.get("name", "?"), f"depends on {', '.join(gone)}, "
                                 f"which was refused in this batch; resubmit after fixing it"))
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
            if self.kb is not None and getattr(self.kb, "store", None) is not None:
                why = check_axis(self.kb, name=it.get("name", ""), kind=it.get("kind", "theorem"),
                                 statement=it.get("statement", ""), item=it, meta=axis_meta)
                if why:
                    refused.add(it.get("name", "?"))
                    rejected.append((it.get("name", "?"), why))
                    continue
            rt, refusal = self._round_trip(it)
            if refusal:
                refused.add(it.get("name", "?"))
                rejected.append((it.get("name", "?"), refusal))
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
            if self._daily:
                meta["daily"] = self._daily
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
            if not (res.ok and res.node):
                refused.add(it.get("name", "?"))
            if res.ok and res.node:
                accepted.append((res.node, rt))
                if meta.get("axis"):
                    self._got_original = True
                if problem is not None and self.problems is not None:
                    self.problems.link(problem.id, res.node.name, role)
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
        if done and self._need_original and not self._got_original:
            # A covered topic gains nothing from more transcription. Without
            # this, a cheap model fills every batch with textbook statements:
            # the prompt asking for one original question was not enough.
            done = False
            lines.append(
                "The accepted declarations are saved. This topic has met its coverage "
                "target, so the call is not done until it contains at least one "
                "`original` question: a result proved here (or in the sources) moved "
                "along one axis, with `baseline`, `axis` and `delta`. Submit it now."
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
    ) -> AgentRun:
        self._topic = topic
        self._rounds = {}
        self._got_original = False
        self._need_original = self.cfg.require_original_when_covered and self._covered(topic)
        memory = getattr(self.kb, "memory", None)
        failed = memory.topic_failures_text(
            topic, focus=f"{frontier}\n{existing}", limit=self.cfg.memory_in_prompt
        ) if memory else ""
        experiments = (memory.search_attempts(topic=topic, kinds=("experiment",), limit=5)
                       if memory else [])
        memory_block = ""
        if failed or experiments:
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
        prompt = f"""\
Propose {batch} new declarations for the topic **{topic}** ({topic_title}),
in the domain **{domain}** ({domain_title}).

The domain:
{domain_desc}

Scope of this topic:
{topic_desc}
{source_block}{hint_block}{problems_block}
{guidance_block}### What this topic already contains
{existing or "(nothing yet -- this area needs its foundations first)"}

### Open statements currently waiting to be proved (do not duplicate these)
{frontier or "(none)"}
{memory_block}
### Overall coverage
{coverage}

Survey the knowledge base, memory and Mathlib, read the sources for how the
field states what you are about to formalize, {'This topic has met its coverage target: the batch must include at least one `original` question, and the call does not end without one. ' if self._need_original else ''}For every `original` theorem pick
its `baseline` from what this topic already holds (above) or from the sources,
move it along one `axis`, and say the `delta`. Try it on small cases with
`experiment` before you state it in general (and `record_counterexample` when
it fails), type-check every statement with `check_statement`, then call
`submit_statements`. Aim for a batch that is
provable in the near term: prefer statements whose dependencies are already
proved, and when you propose something hard, propose the ladder of lemmas
beneath it in the same batch with `depends_on` wired up.

Expect the round-trip check to send some of them back. Leave yourself the turns
to fix and resubmit -- that exchange is where the formalization actually gets
right, and anything still unsubmitted when the budget runs out is discarded.
"""
        return self.run(prompt, max_turns=self.cfg.proposer_max_turns)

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
{paper}{hint}
### What to submit
1. The **definitions** the problem needs. Reuse Mathlib's and this knowledge
   base's (`kb_search`, `mathlib_find_decl`); a new one follows the usual rules
   (`provenance` and `prior_art`, sanity lemmas).
2. The **main statement**: the problem exactly as posed, with
   `open_problem: "{problem.ref}"` and `open_problem_role: "statement"`. If the
   evidence says it is false, state the refutation instead, with role
   `negation`. Do not weaken it to make it provable -- weaker versions are
   step 3.
3. One to four **partial results** that look provable now, each with
   `open_problem: "{problem.ref}"` and role `partial`: the smallest cases
   (often decidable on a computable mirror of the definitions), special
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
