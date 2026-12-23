"""The blind gate before the Referee: two models judge a pitched question from
its statement alone, with nothing about who asks it or why.

The Referee sees the proposer's rationale and passed nearly everything (113
pitches in two weeks of December 2026, none rejected), while a judge shown only
the statements told contrived questions from those papers pose. A question
whose mean vote on naturalness or reach is below `question_blind_floor` is
dropped before the Referee; 0 turns the gate off.
"""
from __future__ import annotations

import dataclasses
import re
from concurrent.futures import ThreadPoolExecutor
from typing import Any, Callable

from .config import Config

SYSTEM = """You sit on the problem committee of a leading mathematics / theoretical computer science journal. You see one question, with nothing about who asks it or why. Judge the QUESTION, not its difficulty, sophistication or precision: a long, technical, sharply quantified statement is not thereby significant or new. Most questions deserve 2 or 3.
naturalness: would a researcher in the area arrive at this question without having seen one particular proof, construction or computation? 1: it exists only inside the asker's own construction (conditions, constants or normalizations chosen to make a guess come out true). 3: a natural follow-up to one paper. 5: anyone who learns the definitions asks it.
reach: what changes in the area when it is answered, either way? 1: nothing outside the question. 3: readers of one line of papers note it. 5: it is cited as the answer to a question the field recognizes.
headline: the question in one plain sentence of at most 25 words, no formulas; if that loses the point, say NONE."""
_SCORE = {"type": "integer", "minimum": 1, "maximum": 5}
SCHEMA = {
    "type": "object",
    "properties": {"headline": {"type": "string"}, "strongest_objection": {"type": "string"},
                   "naturalness": _SCORE, "reach": _SCORE},
    "required": ["headline", "strongest_objection", "naturalness", "reach"],
}
AXES = ("naturalness", "reach")


def judges(cfg: Config, log=None) -> list[tuple[str, Callable[[str], dict]]]:
    """The Referee's model and DeepSeek, each as a function statement -> vote."""
    from .llm import make_llm

    base = dataclasses.replace(cfg.referee or cfg.verifier, effort="low")
    ds = dataclasses.replace(cfg, provider="deepseek")
    pairs = [(cfg, base), (ds, dataclasses.replace(base, model=cfg.deepseek_model))]
    if cfg.provider == "deepseek":
        pairs = pairs[:1]

    def judge(c: Config, spec) -> Callable[[str], dict]:
        llm = make_llm(c, log=log)

        def ask(question: str) -> dict:
            r = llm.call(spec=spec, system=SYSTEM, agent="blind-gate",
                         messages=[{"role": "user",
                                    "content": question + "\n\nAnswer by calling `submit`."}],
                         tools=[{"name": "submit", "description": "Report.",
                                 "input_schema": SCHEMA}])
            return dict(r.tool_uses[0].input)
        return ask

    return [(spec.model, judge(c, spec)) for c, spec in pairs]


def bare(question: str) -> str:
    """The statement without a leading label ("Conjecture.", "Question:")."""
    return re.sub(r"^\s*(Conjecture|Question)[.:]\s*", "", question)


def blind(cfg: Config, questions: list[str], *, log: Callable[[str], None] = print,
          panel: list[tuple[str, Callable[[str], dict]]] | None = None) -> list[dict[str, Any]]:
    """For each question {ok, naturalness, reach, votes, headline, objection}, or
    {ok: None} when not every judge answered -- no judgement is not a pass."""
    panel = judges(cfg, log) if panel is None else panel
    jobs = [(i, m, ask) for i in range(len(questions)) for m, ask in panel
            for _ in range(cfg.question_blind_votes)]

    def one(job):
        i, model, ask = job
        for _ in range(3):
            try:
                a = ask(bare(questions[i]))
                v = {x: int(a[x]) for x in AXES}
                if all(1 <= s <= 5 for s in v.values()):
                    return i, {**v, "model": model, "headline": str(a.get("headline", "")),
                               "objection": str(a.get("strongest_objection", ""))}
            except Exception as e:  # noqa: BLE001 -- a judge that fails is asked again
                log(f"blind gate, {model}: {e!r}"[:200])
        return i, None

    with ThreadPoolExecutor(8) as ex:
        got = list(ex.map(one, jobs))
    out = []
    for i in range(len(questions)):
        votes = [v for j, v in got if j == i and v]
        if {v["model"] for v in votes} != {m for m, _ in panel}:
            out.append({"ok": None, "votes": len(votes)})
            continue
        # Each model weighs the same, however many of its votes came back.
        mean = {}
        for x in AXES:
            per = []
            for m, _ in panel:
                s = [v[x] for v in votes if v["model"] == m]
                per.append(sum(s) / len(s))
            mean[x] = round(sum(per) / len(per), 2)
        worst = min(votes, key=lambda v: v["naturalness"] + v["reach"])
        out.append({"ok": min(mean.values()) >= cfg.question_blind_floor, **mean,
                    "votes": len(votes), "headline": votes[0]["headline"],
                    "objection": worst["objection"]})
    return out
