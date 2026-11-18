"""The screener: an hour's worth of cheap work on one open problem, to say
whether it deserves a frontier session.

By 18 November 2026 the campaigns had gone to two problems at a time, each
with a forecast of 1-3%, and no top result had come. Of the 294 open
problems rated most important, 10 had ever had a deep session and 232 had
no Lean statement; the six main statements the deep sessions did settle
were all of middling importance. So the important ones are screened first,
all of them, cheaply (kb/screen.py): the agent reads the entry and its
source, computes the smallest cases the source leaves open, hunts for a
counterexample, and reports what it found. Only a problem with a signal --
a counterexample candidate, a clear pattern, a reduction to something
finite -- gets a sprint of frontier sessions; a signal is evidence, and the
sprint verifies it, in Lean and against the literature, before anything is
claimed.
"""

from __future__ import annotations

import dataclasses

from .base import Agent, Tool, ToolOutcome
from .tools import compute_tool, computing_text, literature_tools

SIGNALS = ("counterexample", "near_counterexample", "finite_reduction", "pattern",
           "proof_idea", "already_solved", "none", "not_computable")

SYSTEM = """You screen open problems for a research system that proves theorems in Lean
and has frontier models for long attacks. Those are scarce: you decide, cheaply, whether
this problem deserves them. You do not prove it. You look for a SIGNAL by computing.

Work in this order, and stop as soon as you can report:
1. Read the entry. If the source paper is in the corpus, read where it poses the
   problem (`paper_search`, `paper_read`): the exact statement, what the authors proved,
   which cases they checked, and where their method stops.
2. Decide what is computable: the smallest instances the source does NOT cover. If the
   problem is asymptotic, continuous or otherwise has no finite test, report
   `not_computable` at once.
3. Compute (`compute`): first reproduce one case the source reports (a script that
   cannot reproduce a known value proves nothing), then go beyond it. Hunt for a
   counterexample in earnest -- exhaustive up to isomorphism (geng), SAT/ILP for
   existence questions, random and structured families for the rest. Push the size
   until the time limit stops you, and say how far you got.
4. Report with `report`.

Signals, strongest first:
- `counterexample`: a concrete instance your script verified violates the claim, with
  an independent check in the script (not only the solver's word). Print it in full.
- `near_counterexample`: instances that meet the bound with equality or come within one
  step of violating it beyond the source's range, suggesting where one could be found.
- `finite_reduction`: the open part reduces to finitely many cases a computer can
  finish (say which, and how large).
- `pattern`: the new cases show a regularity the source does not state (a formula, an
  extremal structure) that would give a proof route or a sharper conjecture.
- `proof_idea`: no computation needed; you see why the authors' obstacle disappears.
  Rare; be specific or do not claim it.
- `already_solved`: a paper (in the corpus, or one you fetched) settles exactly this
  question. Name it and quote the theorem; score 0. Do not present its result as your
  finding: a counterexample you read is `already_solved`, not `counterexample`.
- `none`: computed beyond the source's range, everything agrees with the conjecture and
  nothing new shows.
- `not_computable`: no finite test.

Be honest and concrete: a wrong `counterexample` wastes hours of a frontier model, and
most problems end in `none` or `not_computable` -- that is a useful answer. Also say
whether this is the CENTRAL question of its source (its main conjecture, in the
abstract or introduction, or a named problem) or a side remark, since only settling a
central one counts as a top result.
"""

SCHEMA = {
    "type": "object",
    "properties": {
        "signal": {"type": "string", "enum": list(SIGNALS)},
        "score": {"type": "integer", "minimum": 0, "maximum": 10,
                  "description": "how much a frontier session is warranted: 9-10 a verified "
                                 "counterexample or a finite reduction within reach; 6-8 a "
                                 "strong near-counterexample or pattern; 3-5 weak hints; "
                                 "0-2 nothing"},
        "central": {"type": "boolean",
                    "description": "the source's central question or a named problem"},
        "summary": {"type": "string",
                    "description": "what you computed, how far, and what it showed; the "
                                   "instance in full if you found one"},
        "next": {"type": "string",
                 "description": "what a frontier session should do first"},
        "experiments": {"type": "array", "items": {"type": "integer"},
                        "description": "the experiment ids `compute` printed that support this"},
    },
    "required": ["signal", "score", "central", "summary", "next"],
}


class Screener(Agent):
    name = "screener"

    def __init__(self, cfg, spec, llm, store, *, memory, corpus, log=None):
        # Its searches get the screen's time limit, not the provers' two minutes.
        cfg = dataclasses.replace(cfg, compute_timeout=cfg.screen_timeout,
                                  compute_threads=cfg.screen_threads)
        super().__init__(cfg, spec, llm, store, log)
        self.memory, self.corpus = memory, corpus
        self.topic = ""

    def system_prompt(self) -> str:
        return SYSTEM + "\n" + computing_text(self.cfg)

    def tools(self) -> list[Tool]:
        def report(a: dict) -> ToolOutcome:
            if a.get("signal") not in SIGNALS:
                return ToolOutcome(f"signal must be one of {', '.join(SIGNALS)}.", is_error=True)
            ran = sum(1 for name, _ in self.tool_calls if name == "compute")
            if a["signal"] in ("counterexample", "near_counterexample", "finite_reduction",
                               "pattern") and not ran:
                return ToolOutcome("That signal needs a computation: run it with `compute` "
                                   "first, or report what you can stand behind.", is_error=True)
            return ToolOutcome("recorded", done=True, result=dict(a, compute_runs=ran))

        tools = literature_tools(self.corpus, allow_fetch=True)
        c = compute_tool(self.memory, self.cfg, agent=self.name, topic=self.topic,
                         max_runs=self.cfg.screen_compute_runs)
        if c is not None:
            tools.append(c)
        tools.append(Tool("report", "Your screening result; ends the session.", SCHEMA, report))
        return tools

    def screen(self, problem) -> dict:
        """The report on one open problem (kb/open_problems.py `OpenProblem`),
        with `ok` False and a `reason` when the agent did not get to one."""
        self.topic = problem.topic
        parts = [f"# {problem.ref}: {problem.title}", problem.statement.strip(),
                 f"Source: {problem.source} ({problem.source_title}), {problem.location}"]
        if problem.quote:
            parts.append(f"The source's words: {problem.quote.strip()[:1500]}")
        if problem.rationale:
            parts.append(f"Why it was listed: {problem.rationale.strip()[:800]}")
        if problem.formalization:
            parts.append(f"A note on formalizing it: {problem.formalization.strip()[:800]}")
        parts.append("Screen it. End with `report`.")
        run = self.run("\n\n".join(parts), max_turns=self.cfg.screen_turns)
        if not run.ok or not isinstance(run.result, dict):
            return {"ok": False, "reason": run.reason or "no report", "turns": run.turns,
                    "elapsed": run.elapsed}
        return dict(run.result, ok=True, turns=run.turns, elapsed=run.elapsed)
