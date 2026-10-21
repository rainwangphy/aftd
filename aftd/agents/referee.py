"""The Referee: scores the Proposer's candidate questions, blind, so the best are kept.

A cheap model asked for "one original question" writes the first one it thinks
of, and the gates that follow can only refuse what is wrong -- a corollary Lean
can derive, a statement automation closes. Nothing compares a weak question
with a better one. So the Proposer submits several candidates, and the Referee
scores them all in one call, side by side, the way a referee ranks submissions:

  significance   who would care about the answer
  novelty        not known, not folklore, not an immediate corollary of known results
  depth          the proof needs an idea, not an unfolding of definitions
  tractability   a realistic route exists with Mathlib and this knowledge base

It does not see the Proposer's own `interest` or `difficulty`, and it sees what
Lean found out about each candidate (`axis_check`). Scores combine by a
weighted geometric mean, so a low dimension pulls the candidate down, and a 1
on any dimension is a veto: a known result, a question nobody would ask, a
definition unfolded, or one with no route at all is not kept however well it
does elsewhere (a mean alone would let (5, 1, 5, 5) through at 3.3). The
Proposer keeps the top few above a threshold; the rest go into memory with the
Referee's critique.
"""

from __future__ import annotations

import math
from dataclasses import dataclass, field
from typing import Any, Callable

from ..kb.questions import AXES

DIMENSIONS = {
    "significance": "Who would care about the answer? 1: nobody -- a curiosity of the "
    "formalization. 3: people working on this topic would note it. 5: it would sit "
    "in the open-questions section of a paper, or settle something people ask about.",
    "novelty": "Is it new? 1: well known, folklore, a textbook exercise, or an immediate "
    "corollary of a known result (name it in `corollary_of`). 3: a natural variation "
    "nobody seems to have written down. 5: a genuinely new question.",
    "depth": "Does the proof need an idea? 1: unfold the definitions and it falls out. "
    "3: a standard argument, carried out with care. 5: needs a new idea or a "
    "non-obvious combination of known ones.",
    "tractability": "Is there a realistic route with Mathlib and the knowledge base as "
    "they are? 1: no idea where to start, or needs a large missing theory. 3: a "
    "plausible route with some missing lemmas. 5: the route is clear.",
}

DEFAULT_WEIGHTS = {"significance": 0.35, "novelty": 0.25, "depth": 0.2, "tractability": 0.2}

# A candidate whose axis label the Referee rejects is scored down, not out: the
# question may still be good, it was described wrongly.
AXIS_MISLABEL_FACTOR = 0.85
# Behind every candidate on a different baseline, at equal standing: two
# variations of one result are worth less than variations of two.
SAME_BASELINE_FACTOR = 0.85

REFEREE_SYSTEM = """\
You are the referee for a research programme that formalizes mathematics in
Lean 4. A proposer has pitched several candidate research questions for one
topic, in words, each a known result (the `baseline`) moved along one named
`axis`. None is formalized yet: only the ones you rank highest will be
formalized and pursued, so your scores decide where the work goes.

Judge them as a referee for a good journal judges a submission's main question:
by what it would mean to answer it, not by how it is worded. Be calibrated and
be harsh -- most candidates from a quick proposal are 2s and 3s, and a 5 is
rare. Score each candidate against the others: the ranking matters more than
the absolute numbers.

What to look for:
* A candidate the knowledge base already holds, or that follows from a known
  result in a line or two (possibly combined with a standard Mathlib lemma),
  has novelty 1 -- name the result in `corollary_of`. Nothing has checked this
  yet: Lean only sees the question once it is formalized.
* A question vague enough that its formalization could go several ways is
  hard to pursue: score tractability down and say what to pin down.
* Something everyone in the area knows is folklore: novelty at most 2, however
  it is phrased.
* A question that *is* an established theorem -- a classical result, a
  textbook theorem, a paper's main result -- is not an original question,
  however important: cite it in `known_theorem`. It is worth formalizing, as a
  literature result with its citation, not as research.
* The `axis` should describe the change truthfully. A "stronger_result" must
  actually imply the baseline (or have strictly weaker hypotheses for the same
  conclusion); an incomparable statement is a `new_setting` or `boundary`.
  Set `axis_ok` false and give the right one in `axis_better` when it is
  mislabeled.
* A candidate may come with computations the proposer ran in Lean, code and
  output shown. Read them: do they support the question as stated (the data
  matches the conjecture, a published bound looks loose, a counterexample is
  real)? A question the data supports, or one that tests a published claim, is
  worth more than the same question asked blind. Computations that do not bear
  on the question count for nothing, and checking a few small instances does
  not make a textbook fact new.
* `comment` is what the proposer reads: one or two sentences, concrete -- what
  would make this question better, or why it is weak.

Answer by calling `submit_reviews` once, with one review per candidate.
"""

REVIEW_SCHEMA = {
    "type": "object",
    "properties": {
        "reviews": {
            "type": "array",
            "items": {
                "type": "object",
                "properties": {
                    "name": {"type": "string"},
                    **{d: {"type": "integer", "minimum": 1, "maximum": 5, "description": t}
                       for d, t in DIMENSIONS.items()},
                    "axis_ok": {"type": "boolean"},
                    # No "" in the enum: Gemini refuses an empty enum value.
                    "axis_better": {"type": "string", "enum": list(AXES),
                                    "description": "only when axis_ok is false: the right axis"},
                    "closest_known": {
                        "type": "string",
                        "description": "the closest known result (knowledge-base node, "
                        "Mathlib lemma or paper theorem), and how this differs",
                    },
                    "corollary_of": {
                        "type": "string",
                        "description": "the known result(s) it follows from immediately, "
                        "or empty",
                    },
                    "known_theorem": {
                        "type": "string",
                        "description": "when the question IS an established theorem "
                        "(published, textbook, classical): its citation. Empty otherwise.",
                    },
                    "comment": {"type": "string"},
                    "escalate": {
                        "type": "string",
                        "description": "only when you cannot judge this question yourself "
                        "-- its field is beyond you, or its evidence needs checking you "
                        "cannot do: why, for a stronger reviewer. Empty otherwise.",
                    },
                },
                "required": ["name", *DIMENSIONS, "axis_ok", "comment"],
            },
        },
    },
    "required": ["reviews"],
}


@dataclass
class Review:
    name: str
    scores: dict[str, int] = field(default_factory=dict)
    score: float = 0.0
    axis_ok: bool = True
    axis_better: str = ""
    closest_known: str = ""
    corollary_of: str = ""
    known_theorem: str = ""
    comment: str = ""
    # Why a stronger reviewer should judge it (Claude Code's inbox), or "".
    escalate: str = ""
    # `error`: the Referee could not run; the candidate is unscored.
    error: str = ""
    # Set by `finish` when a dimension is at 1: never kept, whatever the score.
    veto: str = ""

    def line(self) -> str:
        if self.error:
            return f"{self.name}: not scored ({self.error})"
        dims = " ".join(f"{d[:3]} {self.scores.get(d, '?')}" for d in DIMENSIONS)
        extra = []
        if self.veto:
            extra.append(f"vetoed: {self.veto}")
        if not self.axis_ok:
            extra.append(f"axis should be {self.axis_better or 'different'}")
        if self.corollary_of:
            extra.append(f"corollary of {self.corollary_of}")
        if self.known_theorem:
            extra.append(f"a known theorem ({self.known_theorem}): submit it as `literature` "
                         f"with that source, not as an original question")
        tail = f" [{'; '.join(extra)}]" if extra else ""
        return f"{self.name}: {self.score:.2f} ({dims}){tail} -- {self.comment}"

    def to_meta(self) -> dict[str, Any]:
        out: dict[str, Any] = {"score": round(self.score, 3), "scores": dict(self.scores),
                               "comment": self.comment}
        for k in ("closest_known", "corollary_of", "known_theorem", "axis_better", "error", "veto",
                  "escalate"):
            if getattr(self, k):
                out[k] = getattr(self, k)
        if not self.axis_ok:
            out["axis_ok"] = False
        return out


def combine(scores: dict[str, int], weights: dict[str, float] | None = None) -> float:
    """Weighted geometric mean of the dimension scores (1..5)."""
    w = weights or DEFAULT_WEIGHTS
    total = sum(w.get(d, 0.0) for d in DIMENSIONS) or 1.0
    acc = 0.0
    for d in DIMENSIONS:
        s = min(5, max(1, int(scores.get(d, 1) or 1)))
        acc += w.get(d, 0.0) * math.log(s)
    return math.exp(acc / total)


def finish(r: Review, weights: dict[str, float] | None = None) -> Review:
    """Turn the raw dimension scores into the final score, enforcing consistency."""
    if r.corollary_of.strip():
        # The Referee's own finding, applied whatever novelty it wrote down.
        r.scores["novelty"] = min(int(r.scores.get("novelty", 1) or 1), 1)
    r.score = combine(r.scores, weights)
    if not r.axis_ok:
        r.score *= AXIS_MISLABEL_FACTOR
    low = [d for d in DIMENSIONS if int(r.scores.get(d, 1) or 1) <= 1]
    r.veto = ", ".join([f"{d} 1" for d in low] + (["known theorem"] if r.known_theorem else []))
    return r


def rank(reviews: list[Review], baselines: dict[str, str]) -> list[Review]:
    """Best first. A second candidate on a baseline already represented counts less."""
    order = sorted((r for r in reviews if not r.error), key=lambda r: -r.score)
    seen: set[str] = set()
    adjusted: list[tuple[float, int, Review]] = []
    for i, r in enumerate(order):
        b = (baselines.get(r.name) or "").strip()
        eff = r.score * (SAME_BASELINE_FACTOR if b and b in seen else 1.0)
        if b:
            seen.add(b)
        adjusted.append((eff, i, r))
    adjusted.sort(key=lambda t: (-t[0], t[1]))
    return [r for _, _, r in adjusted]


class Referee:
    """One structured call scoring a batch of candidates together."""

    name = "referee"

    def __init__(self, cfg, spec, llm, log: Callable[[str], None] | None = None):
        self.cfg = cfg
        self.spec = spec
        self.llm = llm
        self.log = log or (lambda m: None)

    def score(self, *, topic: str, candidates: list[dict[str, Any]], context: str) -> list[Review]:
        """Reviews in candidate order; every candidate gets one, `error` on failure."""
        blocks = []
        for i, c in enumerate(candidates, 1):
            lines = [f"### Candidate {i}: `{c['name']}`",
                     f"The question: {c.get('informal', '').strip()}"]
            if c.get("statement"):
                lines.append(f"Lean:\n```lean\n{c['statement'].strip()}\n```")
            lines += [f"Axis: {c.get('axis', '')} -- baseline `{c.get('baseline', '')}`",
                      f"What changed: {c.get('delta', '')}"]
            if c.get("baseline_statement"):
                lines.append(f"The baseline in Lean:\n```lean\n{c['baseline_statement'].strip()}\n```")
            if c.get("axis_check"):
                lines.append(f"What Lean found about the relation: {c['axis_check']}")
            if c.get("rationale"):
                lines.append(f"Proposer's case for it: {c['rationale'].strip()}")
            if c.get("source"):
                lines.append(f"Cited: {c['source'].strip()}")
            if c.get("plan"):
                lines.append(f"How the proposer would attack it: {c['plan'].strip()}")
            if c.get("pattern"):
                lines.append(f"Found by: {c['pattern']}")
            if c.get("evidence"):
                lines.append(f"What the proposer says the computations showed: {c['evidence'].strip()}")
            for j, e in enumerate(c.get("experiments") or [], 1):
                lines.append(f"Computation {j} ({e.get('question', '').strip()}):\n"
                             f"```{e.get('language') or 'lean'}\n"
                             f"{e.get('code', '').strip()[:1500]}\n```\nLean's output:\n```\n"
                             f"{e.get('output', '').strip()[:1500]}\n```")
            if c.get("no_computation"):
                lines.append(f"No small cases computed, because: {c['no_computation'].strip()}")
            blocks.append("\n".join(lines))
        prompt = (
            f"Topic: **{topic}**\n\n{context.strip()}\n\n"
            f"## The candidates ({len(candidates)})\n\n" + "\n\n".join(blocks)
            + "\n\nScore every candidate, then call `submit_reviews`."
        )
        tool = {"name": "submit_reviews", "description": "Report your reviews.",
                "input_schema": REVIEW_SCHEMA}
        messages: list[dict] = [{"role": "user", "content": prompt}]
        raw: list[dict] = []
        try:
            for _ in range(3):
                reply = self.llm.call(spec=self.spec, system=REFEREE_SYSTEM, messages=messages,
                                      tools=[tool], agent="referee")
                hit = next((tu for tu in reply.tool_uses if tu.name == "submit_reviews"), None)
                if hit is not None:
                    raw = list(dict(hit.input).get("reviews") or [])
                    break
                messages.append({"role": "assistant", "content": reply.message.content})
                messages.append({"role": "user", "content": "Answer by calling `submit_reviews`. Do that now."})
            else:
                raise RuntimeError("no structured answer after 3 attempts")
        except Exception as e:
            self.log(f"referee: {type(e).__name__}: {e}")
            return [Review(name=c["name"], error=f"{type(e).__name__}") for c in candidates]

        weights = self.cfg.question_weights
        by_name = {str(r.get("name", "")).strip().strip("`"): r for r in raw}
        out = []
        for i, c in enumerate(candidates):
            r = by_name.get(c["name"])
            if r is None and len(raw) == len(candidates):
                r = raw[i]  # a misspelled name, one review per candidate in order
            if r is None:
                out.append(Review(name=c["name"], error="the referee did not review it"))
                continue
            out.append(finish(Review(
                name=c["name"],
                scores={d: int(r.get(d, 1) or 1) for d in DIMENSIONS},
                axis_ok=bool(r.get("axis_ok", True)),
                axis_better=str(r.get("axis_better") or ""),
                closest_known=str(r.get("closest_known") or "").strip(),
                corollary_of=str(r.get("corollary_of") or "").strip(),
                known_theorem=str(r.get("known_theorem") or "").strip(),
                comment=str(r.get("comment") or "").strip(),
                escalate=str(r.get("escalate") or "").strip(),
            ), weights))
        return out
