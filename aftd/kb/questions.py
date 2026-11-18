"""What an `original` statement is a variation *of*: axis, baseline, delta.

An original statement asked in a vacuum is hard to judge and easy to get
wrong -- too trivial, too ambitious, or a restatement nobody noticed. A
researcher's new question is almost always a known result moved along one
named axis: a new modelling assumption, a new setting, a stronger conclusion.
So every original theorem says which result it starts from (`baseline`), which
axis it moves along (`axis`) and what exactly changed (`delta`). That makes the
question controllable, and it makes part of "is this reasonable?" checkable:
when the baseline is in Lean, Lean is asked how the two statements relate.

  stronger_result  the new statement must not follow from the baseline (else it
                   is equivalent or weaker); when Lean derives the baseline from
                   it, the strengthening is verified
  other axes       the new statement must not follow from the baseline by
                   automation -- that would be a corollary, not a question

Deep relationships are beyond a bounded probe, so "unknown" lets the statement
through, flagged for triage. Only what Lean shows is refused.
"""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

AXES = {
    "new_assumption": "the baseline under a changed modelling assumption (e.g. additive -> "
    "submodular valuations, complete -> incomplete information, a weaker regularity condition)",
    "new_setting": "the baseline's question in a new setting or scenario (divisible -> "
    "indivisible goods, two agents -> n, static -> online/dynamic, finite -> infinite)",
    "stronger_result": "a stronger conclusion, or the same conclusion from weaker hypotheses",
    "converse": "the converse, or a characterisation (one-way implication -> iff)",
    "quantitative": "an explicit bound or rate where the baseline gives existence or asymptotics",
    "tightness": "the baseline's bound is attained, or cannot be improved",
    "bridge": "the baseline's tools or conclusion carried into another topic",
    "boundary": "a counterexample or limit showing how far the baseline extends",
}

# Where a question came from, or how it was found: the patterns of the
# `pose-research-questions` skill. Recorded on every pitch, so what each
# pattern yields can be counted.
PATTERNS = {
    "open_question": "a question a paper poses, or the part of it that can be settled",
    "parameter_gap": "a theorem proved only for some parameters: what about the rest",
    "small_cases": "a quantity computed exactly for small parameters, against the published bound",
    "test_conjecture": "a published conjecture or formula tested on small cases",
    "hypothesis_necessity": "is each hypothesis of a recent theorem needed",
    "equality_cases": "when a bound is attained; the extremal objects",
    "transfer": "a recent result in a neighbouring setting where its proof breaks",
    "bridge": "two recent results from different papers or topics, connected",
    "quantitative": "an existential or asymptotic result made explicit",
    "stalled_step": "the step an attack on an open problem stuck at, made a question of its own",
    "after_breakthrough": "what a result that just settled a known problem leaves open",
}

QUESTION_SKILL = Path(".claude") / "skills" / "pose-research-questions" / "SKILL.md"


def question_skill(root: Path) -> str:
    """The skill's body (without its front matter and title), or '' when it is missing."""
    try:
        text = (root / QUESTION_SKILL).read_text()
    except OSError:
        return ""
    if text.startswith("---"):
        end = text.find("\n---", 3)
        if end != -1:
            text = text[end + 4:]
    text = text.strip()
    if text.startswith("# "):
        text = text.split("\n", 1)[1] if "\n" in text else ""
    return text.strip()


_IDENT = re.compile(r"[^\W\d][\w.'₀-₉]*\Z")


def needs_axis(kind: str, meta: dict[str, Any]) -> bool:
    """An original theorem that is not a piece of an open problem or a refutation."""
    return (
        kind == "theorem"
        and (meta.get("provenance") or "").strip() == "original"
        and not meta.get("open_problem_id")
        and not meta.get("refutes")
    )


def check_pitch(kb, *, item: dict[str, Any], meta: dict[str, Any]) -> tuple[str, str]:
    """The checks that need no Lean statement: the three fields, and a baseline that stands.

    Returns (refusal, baseline statement or name to probe against); on no
    refusal the axis fields are written into `meta`. Used on a pitched question
    before it is scored, and again by `check_axis` once it is formalized.
    """
    axis = (item.get("axis") or "").strip()
    baseline = (item.get("baseline") or "").strip()
    delta = (item.get("delta") or "").strip()
    if axis not in AXES or not baseline or not delta:
        missing = [k for k, v in (("axis", axis in AXES), ("baseline", baseline), ("delta", delta)) if not v]
        return (
            f"an `original` theorem says what it is a variation of: missing or invalid "
            f"{', '.join(missing)}. `baseline` is the known result it starts from (a "
            f"knowledge-base node, a Mathlib name, or a cited theorem); `axis` is one of "
            f"{', '.join(AXES)}; `delta` says exactly what changed."
        ), ""
    meta.update(axis=axis, baseline=baseline, delta=delta)

    node = kb.store.by_name(baseline)
    if node is not None:
        if node.status == "rejected":
            return f"the baseline `{baseline}` was retired; build on something that stands", ""
        if node.kind != "theorem":
            meta["axis_check"] = "baseline is a definition; not probed"
            return "", ""
        return "", node.statement
    if _IDENT.match(baseline):
        free = getattr(kb.env, "name_is_free", None)
        if free is not None and free(baseline):
            return (
                f"the baseline `{baseline}` is neither a knowledge-base node nor a Lean "
                f"constant. Name an existing result, or cite it in words (paper and theorem)."
            ), ""
        return "", baseline
    meta["axis_check"] = "baseline cited, not in Lean; not probed"
    return "", ""


def check_axis(kb, *, name: str, kind: str, statement: str, item: dict[str, Any],
               meta: dict[str, Any]) -> str:
    """Refusal text, or '' -- and on '' the axis fields are written into `meta`."""
    if not needs_axis(kind, meta):
        return ""
    why, base_stmt = check_pitch(kb, item=item, meta=meta)
    if why or not base_stmt:
        return why
    axis, baseline = meta["axis"], meta["baseline"]

    implies = getattr(kb.env, "implies", None)
    if implies is None or not kb.cfg.question_axis_probe:
        return ""
    hb = kb.cfg.trivial_probe_heartbeats
    try:
        down = implies(base_stmt, statement, hb)  # does the baseline give it?
        if axis == "stronger_result":
            up = implies(statement, base_stmt, hb) if down != "yes" else "skipped"
        else:
            up = ""
    except Exception as e:  # a probe is evidence, never a gate failure
        kb.log(f"questions: implication probe failed: {e}")
        return ""

    if down == "yes":
        if axis == "stronger_result":
            return (
                f"not stronger: Lean derives it from the baseline `{baseline}` directly, so "
                f"it is equivalent to it or weaker. Strengthen the conclusion or weaken the "
                f"hypotheses for real."
            )
        return (
            f"not a new question: Lean derives it from the baseline `{baseline}` directly, so "
            f"it is a corollary of what is known. Change the {axis.replace('_', ' ')} enough "
            f"that the baseline's argument no longer applies as is."
        )
    if axis == "stronger_result":
        meta["axis_check"] = (
            "verified stronger: Lean derives the baseline from it" if up == "yes"
            else "strength unverified: Lean could not derive the baseline from it"
        )
    else:
        meta["axis_check"] = (
            "the baseline does not give it by automation"
            if down == "unknown" else "the statement is closed by automation alone"
        )
    return ""
