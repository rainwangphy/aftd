"""Round-trip verification: Lean -> natural language -> comparison.

The problem
-----------
The Proposer submits a pair: an informal English statement and a Lean signature.
Lean checks that the signature *elaborates*, which says nothing about whether it
says what the English says. Swapped quantifiers, a reversed implication, a
hypothesis that should have been a conclusion, a definition that no object
satisfies -- all of these type-check perfectly, and all of them produce a
machine-checked proof of the wrong theorem, which is worse than no proof because
it looks like progress.

The check
---------
Two blind translations, in opposite directions, and both have to agree.

*Backward, Lean -> English.* A model is shown the Lean and *not* the English,
together with the Lean definitions of every knowledge-base symbol the statement
mentions (unfolded, so a private definition cannot hide behind its name), and
says in English what the Lean asserts. A judge compares that reading with what
the Proposer claimed. This catches a Lean statement that does not say what its
caption says.

*Forward, English -> Lean.* A second model is shown the English and *not* the
Proposer's Lean, and writes its own Lean statement. Lean itself then tries to
derive each version from the other; where a tactic settles it, that is a
machine-checked verdict, and where it does not, a judge compares the two
signatures. This catches the other half: an English statement too vague to
determine a formalization, and a Lean statement that quietly drifts from the
only reading the English supports.

Neither direction subsumes the other. A back-translation agrees with a caption
that was written loosely enough to fit anything; a forward translation exposes
that, because two independent formalizations of a vague sentence disagree. And a
forward translation can miss what the back-translation sees, since the
formalizer never looks at the statement under check.

Blindness is the whole design. A model shown both texts will rationalise one
into agreement with the other; a model shown one has to read what is written.

Disagreement is not a verdict, it is feedback: the report goes back to the
Proposer as a rejected submission, carrying both the blind reading and the blind
formalization, it revises the Lean (or the English) and resubmits, and the round
trip runs again. `Config.roundtrip_max_rounds` bounds how many times one
declaration may go around before it is dropped.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Any

from ..config import Config, ModelSpec
from ..kb import Store
from ..kb.lean_import import definition_context
from ..lean import DEFINITION_KINDS, LeanEnv, rename_declaration
from .prompts import (
    BACKTRANSLATOR_SYSTEM,
    FORMALIZER_SYSTEM,
    JUDGE_SYSTEM,
    LEAN_JUDGE_SYSTEM,
)

_IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
_STR = {"type": "string"}

_BACK_SCHEMA = {
    "type": "object",
    "properties": {
        "reading": {
            **_STR,
            "description": "what the Lean declaration asserts, in English, with "
            "every quantifier and hypothesis made explicit and in order",
        },
        "unfolded": {
            **_STR,
            "description": "the same statement with every non-Mathlib definition "
            "unfolded to primitive terms",
        },
        "concerns": {
            "type": "array",
            "items": _STR,
            "description": "vacuity, degenerate cases, suspicious binders -- empty "
            "if there are none",
        },
    },
    "required": ["reading"],
}

_JUDGE_SCHEMA = {
    "type": "object",
    "properties": {
        "verdict": {
            "type": "string",
            "enum": ["faithful", "imprecise", "mismatch"],
            "description": "faithful: the same mathematical content, wording aside. "
            "imprecise: the same content but the English omits or blurs a "
            "hypothesis. mismatch: they assert different things.",
        },
        "issues": {
            "type": "array",
            "items": _STR,
            "description": "one line per concrete difference, naming the binder, "
            "hypothesis or direction that differs",
        },
        "vacuous": {
            "type": "boolean",
            "description": "true if the Lean statement is trivially true: empty "
            "domain, contradictory hypotheses, or a predicate nothing satisfies",
        },
        "agreed_informal": {
            **_STR,
            "description": "the English statement to store: what the Lean actually "
            "says, in the terminology of the field",
        },
        "fix_hint": {
            **_STR,
            "description": "on mismatch, what the Proposer should change",
        },
    },
    "required": ["verdict", "issues", "agreed_informal"],
}


_FORMALIZE_SCHEMA = {
    "type": "object",
    "properties": {
        "statement": {
            **_STR,
            "description": "the Lean 4 declaration, under the name you are given: "
            "a theorem as its signature, up to but NOT including `:=`; a "
            "definition in full, `:=` and body included -- a definition's body "
            "is what it says, and a bodiless one says nothing",
        },
        "ambiguities": {
            "type": "array",
            "items": _STR,
            "description": "every choice the English did not pin down and you had "
            "to make -- empty if it determined the statement completely",
        },
        "gaps": {
            "type": "array",
            "items": _STR,
            "description": "concepts the English needs that neither Mathlib nor the "
            "given definitions provide",
        },
    },
    "required": ["statement"],
}

_LEAN_JUDGE_SCHEMA = {
    "type": "object",
    "properties": {
        "verdict": {
            "type": "string",
            "enum": ["equivalent", "weaker", "stronger", "different"],
            "description": "how the statement under check relates to the one "
            "written independently from the English",
        },
        "issues": {
            "type": "array",
            "items": _STR,
            "description": "one line per concrete difference in binders, "
            "hypotheses, conclusion or domain",
        },
        "english_ambiguous": {
            "type": "boolean",
            "description": "true when both signatures are defensible readings of "
            "the English, so the English is what needs fixing",
        },
        "fix_hint": {**_STR, "description": "what to change, when they differ"},
    },
    "required": ["verdict", "issues"],
}


def symbol_context(store: Store, source: str, max_depth: int = 2, *, definitions: str = "") -> str:
    """Lean sources of the knowledge-base symbols this declaration mentions.

    Definitions are included with their bodies and expanded transitively: a
    back-translation of `P_eq_NP` is worthless unless the reader can see
    what this knowledge base means by `P` and by `NP`.
    """
    seen: set[str] = set()
    blocks = [definitions] if definitions else []
    frontier = [(source, 0), (definitions, 0)]
    while frontier:
        text, depth = frontier.pop(0)
        if depth > max_depth:
            continue
        for ident in dict.fromkeys(_IDENT.findall(text)):
            if ident in seen:
                continue
            node = store.by_name(ident)
            if node is None or node.status == "rejected":
                continue
            seen.add(ident)
            is_def = node.kind in DEFINITION_KINDS
            body = f" {node.proof.strip()}" if (is_def and node.proof) else ""
            blocks.append(
                f"-- {node.kind} defined in this knowledge base"
                f"{' (a DEFINITION: read it, do not trust its name)' if is_def else ''}\n"
                f"{node.statement.strip()}{body}"
            )
            if is_def:
                frontier.append((f"{node.statement} {node.proof}", depth + 1))
    if not blocks:
        return "(the statement uses only Mathlib and Lean core symbols)"
    return "\n\n".join(blocks)


@dataclass
class RoundTripResult:
    """What both directions found, and the single verdict they combine to."""

    verdict: str = "faithful"  # faithful | imprecise | mismatch | error

    # Backward: Lean -> English. Does the Lean say what the caption says?
    reading: str = ""
    unfolded: str = ""
    issues: list[str] = field(default_factory=list)
    concerns: list[str] = field(default_factory=list)
    vacuous: bool = False
    agreed_informal: str = ""
    fix_hint: str = ""

    # Forward: English -> Lean. Does the caption determine this formalization?
    formalization: str = ""
    lean_verdict: str = (
        "skipped"  # equivalent|weaker|stronger|different|unknown|skipped
    )
    lean_issues: list[str] = field(default_factory=list)
    lean_probe: str = ""  # what Lean itself managed to derive
    ambiguities: list[str] = field(default_factory=list)
    english_ambiguous: bool = False
    lean_fix_hint: str = ""

    rounds: int = 0

    @property
    def nl_ok(self) -> bool:
        """`imprecise` passes: the English is rewritten to the agreed reading."""
        return self.verdict in ("faithful", "imprecise") and not self.vacuous

    @property
    def lean_ok(self) -> bool:
        """`unknown` and `skipped` pass -- absence of evidence is not evidence."""
        return self.lean_verdict in ("equivalent", "unknown", "skipped")

    @property
    def ok(self) -> bool:
        return self.nl_ok and self.lean_ok

    def report(self) -> str:
        lines = [
            f"Round-trip check -- English {self.verdict}"
            + (", VACUOUS" if self.vacuous else "")
            + f"; Lean {self.lean_verdict}"
            + (", the English is ambiguous" if self.english_ambiguous else "")
            + ":",
        ]
        if self.reading:
            lines += [
                "  [Lean -> English] Read back from your Lean, "
                "without seeing your English:",
                f"    {self.reading.strip()}",
            ]
        if self.unfolded and self.unfolded.strip() != self.reading.strip():
            lines += [
                "  With every definition unfolded:",
                f"    {self.unfolded.strip()}",
            ]
        for c in self.concerns:
            lines.append(f"  ! {c}")
        for i in self.issues:
            lines.append(f"  - {i}")
        if self.fix_hint:
            lines.append(f"  Fix: {self.fix_hint}")
        if self.formalization:
            lines += [
                "  [English -> Lean] Formalized from your English alone, "
                "without seeing your Lean:",
                "    " + self.formalization.strip().replace("\n", "\n    "),
            ]
        if self.lean_probe:
            lines.append(f"  Lean's own equivalence probe: {self.lean_probe}")
        for a in self.ambiguities:
            lines.append(f"  ? your English left this open: {a}")
        for i in self.lean_issues:
            lines.append(f"  - {i}")
        if self.lean_fix_hint:
            lines.append(f"  Fix: {self.lean_fix_hint}")
        return "\n".join(lines)

    def to_meta(self) -> dict[str, Any]:
        return {
            "verdict": self.verdict,
            "reading": self.reading,
            "issues": self.issues,
            "vacuous": self.vacuous,
            "formalization": self.formalization,
            "lean_verdict": self.lean_verdict,
            "lean_issues": self.lean_issues,
            "lean_probe": self.lean_probe,
            "english_ambiguous": self.english_ambiguous,
            "rounds": self.rounds,
        }


class RoundTrip:
    """Runs the Lean -> English -> comparison loop for one declaration."""

    def __init__(
        self, cfg: Config, llm, store: Store, log=None, env: LeanEnv | None = None
    ):
        self.cfg = cfg
        self.llm = llm
        self.store = store
        self.log = log or (lambda m: None)
        # Optional: without it the two Lean statements are compared by a model
        # only, which is weaker but still worth having (`aftd audit` runs that
        # way rather than paying 90s to warm a REPL).
        self.env = env
        self.spec: ModelSpec = cfg.verifier

    # --------------------------------------------------------------- steps
    def back_translate(self, *, lean: str, context: str) -> dict:
        prompt = f"""\
Read this Lean 4 declaration and say what it asserts.

```lean
{lean.strip()}
```

### Symbols it uses that are defined in this knowledge base, not in Mathlib
```lean
{context}
```

Report the `reading`, the `unfolded` form, and any `concerns`. You have not been
told what this declaration is *supposed* to say, and you must not guess: describe
what is written.
"""
        return self._ask(
            BACKTRANSLATOR_SYSTEM,
            prompt,
            "report_reading",
            _BACK_SCHEMA,
            agent="backtranslate",
        )

    def compare(self, *, informal: str, lean: str, reading: str, unfolded: str) -> dict:
        unfolded_block = (
            f"### The same reading, definitions unfolded\n{unfolded.strip()}\n"
            if unfolded.strip()
            else ""
        )
        prompt = f"""\
### What the Proposer claims this declaration says
{informal.strip()}

### What an independent reader, shown only the Lean, understood it to say
{reading.strip()}

{unfolded_block}
### The Lean itself
```lean
{lean.strip()}
```

Do these two English statements assert the same mathematical proposition? Judge
the content, not the wording.
"""
        return self._ask(
            JUDGE_SYSTEM, prompt, "report_verdict", _JUDGE_SCHEMA, agent="judge"
        )

    # ------------------------------------------------- forward: English -> Lean
    def formalize(self, *, informal: str, name: str, kind: str, context: str) -> dict:
        """Write Lean from the English alone, without seeing the Lean under check.

        The symbol context is shared with the back-translation, which does leak
        *which* knowledge-base definitions are in play -- but not the statement,
        and a person formalizing from a paper also knows what the library holds.
        Withholding it would only produce statements that name things that do not
        exist, which tests nothing.
        """
        # A theorem's content is its signature, and appending a body would only
        # be a proof nobody asked for. A definition is the other way round: the
        # body *is* the content, and a signature-only answer is empty. Asking
        # for the signature either way rejected every definition on the ground
        # that the independent version had no body -- which it had been told not
        # to write.
        shape = (
            "Give the whole declaration, `:=` and body included."
            if kind in DEFINITION_KINDS
            else "Give the signature only -- everything up to but not including `:=`."
        )
        prompt = f"""\
Formalize this statement in Lean 4, as a `{kind}` named `{name}`.

### The statement
{informal.strip()}

### Definitions available besides Mathlib
```lean
{context}
```

{shape} Record in `ambiguities` every choice the English left to you.
"""
        return self._ask(
            FORMALIZER_SYSTEM,
            prompt,
            "report_formalization",
            _FORMALIZE_SCHEMA,
            agent="formalize",
        )

    # Tier 1: is the goal *definitionally* the assumption? `exact` succeeds only
    # up to defeq, so it cannot close a goal without genuinely using `h` -- which
    # is what makes this tier trustworthy with no control run.
    _DEFEQ = "  first\n    | exact h\n    | (intros; exact h)\n    | apply h\n"
    # Tier 2: is the goal *derivable* from the assumption? These search, so they
    # can close goals on their own, and every use needs the control below.
    _SEARCH = (
        "  first\n"
        "    | (intros; solve_by_elim [h])\n"
        "    | tauto\n"
        "    | simp_all\n"
        "    | aesop\n"
    )

    def lean_probe(
        self, original: str, candidate: str, *, is_definition: bool = False
    ) -> tuple[str, str]:
        """Ask Lean whether the two statements are the same proposition.

        Each side is assumed with `sorry` and the other is derived from it. The
        `sorry` is the assumption, not a hole in the argument: the derivation
        itself has to go through, so a success is real evidence.

        Two tiers, because they need different care. `exact h` succeeds only when
        the goal is definitionally the assumption, so it cannot cheat -- that is
        the tier that fires on the common case, one statement written two ways.
        The searching tactics are stronger but can close a goal *without* the
        assumption, and then the derivation says nothing about the two statements:
        `∃ m : ℕ, n ≤ m` and `∃ m : ℕ, n < m` are different statements that
        `aesop` proves outright. So that tier runs against a control that
        withholds the assumption, and is discarded when the control also passes.

        Silence is the normal outcome for anything deep, and that is fine: this
        is dispositive when it fires and says `unknown` when it does not.
        """
        if self.env is None:
            return "skipped", "no Lean environment attached"
        if not original.strip() or not candidate.strip():
            return "unknown", "one side is empty"
        if is_definition:
            # `have h := @rtAssume` gives a value, not a hypothesis, and no
            # tactic here can turn one definition into a proof of another. Six
            # elaborations that were always going to fail, and their failure
            # read as evidence of a difference.
            return "skipped", (
                "the probe derives one proposition from another, which two "
                "definitions are not -- the reading below is what settles this"
            )

        def elaborates(src: str) -> bool:
            try:
                # A short leash: `aesop` and `simp_all` will happily spend the
                # full proof timeout here, and up to six of these run per check.
                # A probe that has to think hard was never going to be the cheap
                # machine-checked answer this tier exists to provide.
                return self.env.elaborate(
                    f"set_option maxHeartbeats {self.cfg.roundtrip_probe_heartbeats}\n{src}",
                    allow_sorry=True,
                    timeout=min(
                        self.cfg.check_timeout, self.cfg.roundtrip_probe_timeout
                    ),
                ).ok
            except Exception as e:
                self.log(f"roundtrip: Lean probe failed: {type(e).__name__}: {e}")
                return False

        def derive(assume: str, goal: str, tag: str, tactics: str) -> bool:
            return elaborates(
                f"{rename_declaration(assume, f'rtAssume{tag}')} := sorry\n\n"
                f"{rename_declaration(goal, f'rtGoal{tag}')} := by\n"
                f"  have h := @rtAssume{tag}\n" + tactics
            )

        if derive(original, candidate, "DefA", self._DEFEQ) and derive(
            candidate, original, "DefB", self._DEFEQ
        ):
            return "equivalent", (
                "Lean accepted each statement as a proof of the other, so they are "
                "the same proposition up to definitional unfolding"
            )

        # A goal a search tactic closes on its own would follow from anything.
        trivial = elaborates(
            f"{rename_declaration(candidate, 'rtCtlA')} := by\n"
            f"  have h := trivial\n" + self._SEARCH
        ) or elaborates(
            f"{rename_declaration(original, 'rtCtlB')} := by\n"
            f"  have h := trivial\n" + self._SEARCH
        )
        if trivial:
            return "unknown", (
                "a tactic proves at least one of these outright, so a derivation "
                "between them would prove nothing -- the probe cannot separate "
                "them (and one of them may simply be trivial)"
            )
        fwd = derive(original, candidate, "Fwd", self._SEARCH)
        bwd = derive(candidate, original, "Bwd", self._SEARCH)
        if fwd and bwd:
            return "equivalent", "Lean derived each statement from the other"
        if fwd:
            return "unknown", (
                "Lean derived the independent formalization from yours, but not "
                "the other way round -- yours may be strictly stronger"
            )
        if bwd:
            return "unknown", (
                "Lean derived yours from the independent formalization, but not "
                "the other way round -- yours may be strictly weaker"
            )
        return "unknown", "no tactic settled it either way (this is the usual case)"

    def compare_lean(
        self,
        *,
        informal: str,
        original: str,
        candidate: str,
        probe: str,
        is_definition: bool = False,
    ) -> dict:
        noun = "Definition" if is_definition else "Statement"
        question = (
            "Do A and B define the same notion? Compare the bodies, not the "
            "wording: two definitions can spell the same condition differently. "
            "If either side gives no body, say so as the difference."
            if is_definition
            else "Does A assert the same proposition as B?"
        )
        prompt = f"""\
### The English both were written from
{informal.strip()}

### {noun} A -- the one under check
```lean
{original.strip()}
```

### {noun} B -- written from the English alone, by someone who had not seen A
```lean
{candidate.strip()}
```

### Lean's automated equivalence probe
{probe}

{question} If not, say how they differ and whether the English was ambiguous
enough to license both.
"""
        return self._ask(
            LEAN_JUDGE_SYSTEM,
            prompt,
            "report_lean_verdict",
            _LEAN_JUDGE_SCHEMA,
            agent="lean_judge",
        )

    # ---------------------------------------------------------------- entry
    def check(
        self, *, name: str, kind: str, lean: str, informal: str, helpers: str = ""
    ) -> RoundTripResult:
        """Run both directions and combine them into one verdict.

        Either direction can fail the statement on its own. They fail it for
        different reasons -- the backward one because the Lean does not say what
        the caption says, the forward one because the caption does not determine
        the Lean -- and a statement is only right when both hold.
        """
        if not informal.strip():
            return RoundTripResult(
                verdict="mismatch",
                issues=["no informal statement was given, so nothing can be compared"],
                fix_hint="write the English statement the way the literature states it",
            )
        res = RoundTripResult()
        is_definition = kind in DEFINITION_KINDS
        try:
            definitions = definition_context(helpers)
            context = symbol_context(self.store, lean, definitions=definitions)
            back = self.back_translate(lean=lean, context=context)
            res.reading = (back.get("reading") or "").strip()
            if not res.reading:
                raise ValueError("back-translation returned nothing")
            res.unfolded = (back.get("unfolded") or "").strip()
            res.concerns = [str(x) for x in (back.get("concerns") or [])]
            cmp = self.compare(
                informal=informal,
                lean=lean,
                reading=res.reading,
                unfolded=res.unfolded,
            )
            res.verdict = str(cmp.get("verdict", "mismatch"))
            res.issues = [str(x) for x in (cmp.get("issues") or [])]
            res.vacuous = bool(cmp.get("vacuous"))
            res.agreed_informal = (cmp.get("agreed_informal") or "").strip()
            res.fix_hint = (cmp.get("fix_hint") or "").strip()
        except Exception as e:  # never let the gate take the run down
            self.log(f"roundtrip: {name}: back-translation: {type(e).__name__}: {e}")
            return RoundTripResult(
                verdict="error",
                issues=[f"the round-trip check could not run ({type(e).__name__})"],
            )

        if not self.cfg.roundtrip_forward:
            return res
        # The forward direction still runs when the backward one already failed:
        # the two reports together tell the Proposer which text is wrong, and
        # that is exactly what one round of feedback should carry.
        try:
            fwd = self.formalize(
                informal=informal, name=f"{name}_rt", kind=kind, context=context
            )
            res.formalization = (fwd.get("statement") or "").strip()
            res.ambiguities = [str(x) for x in (fwd.get("ambiguities") or [])]
            res.ambiguities += [
                f"needs a concept nothing here provides: {x}"
                for x in (fwd.get("gaps") or [])
            ]
            if not res.formalization:
                raise ValueError("the formalizer returned nothing")
            probe_verdict, probe_detail = (
                self.lean_probe(lean, res.formalization, is_definition=is_definition)
                if self.cfg.roundtrip_lean_probe
                else ("skipped", "the Lean equivalence probe is switched off")
            )
            res.lean_probe = probe_detail
            if probe_verdict == "equivalent":
                # Lean derived each from the other. That is not an opinion, so
                # there is nothing for a model to add and no call to pay for.
                res.lean_verdict = "equivalent"
                return res
            cmp2 = self.compare_lean(
                informal=informal,
                original=lean,
                candidate=res.formalization,
                probe=probe_detail,
                is_definition=is_definition,
            )
            res.lean_verdict = str(cmp2.get("verdict", "different"))
            res.lean_issues = [str(x) for x in (cmp2.get("issues") or [])]
            res.english_ambiguous = bool(cmp2.get("english_ambiguous"))
            res.lean_fix_hint = (cmp2.get("fix_hint") or "").strip()
        except Exception as e:
            # A failed forward pass must not reject a statement the backward
            # pass accepted: `unknown` is the honest verdict, and it passes.
            self.log(f"roundtrip: {name}: forward pass: {type(e).__name__}: {e}")
            res.lean_verdict = "unknown"
            res.lean_probe = f"the forward direction could not run ({type(e).__name__})"
        return res

    # ----------------------------------------------------------- plumbing
    def _ask(
        self, system: str, prompt: str, tool: str, schema: dict, *, agent: str
    ) -> dict:
        """One structured call. Tool use is the only accepted way to answer."""
        tool_spec = {
            "name": tool,
            "description": "Report your findings.",
            "input_schema": schema,
        }
        messages: list[dict] = [{"role": "user", "content": prompt}]
        for attempt in range(3):
            reply = self.llm.call(
                spec=self.spec,
                system=system,
                messages=messages,
                tools=[tool_spec],
                agent=agent,
            )
            for tu in reply.tool_uses:
                if tu.name == tool:
                    return dict(tu.input)
            messages.append({"role": "assistant", "content": reply.message.content})
            messages.append(
                {
                    "role": "user",
                    "content": f"Answer by calling `{tool}`. Do that now.",
                }
            )
        raise RuntimeError(f"{agent}: no structured answer after 3 attempts")
