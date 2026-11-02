"""Before a statement goes up to the frontier agents: is it worth their time?

Of the 161 statements the frontier agents returned in the week to
2 November, 65 were an open problem itself -- a paper's open question
stated as if the paper proved it, or the crux a decomposition of an open
problem came down to, as hard as the problem -- and the frontier session
said so after reading it, which the cheap model can say first. One call per
statement handed up, with the statement, its source and the open problem it
serves. `open_crux` is parked with the reason instead of handed up (an open
problem's main statement has its own way up: the deep queue and the
campaigns); everything else goes up, a suspected false one flagged so the
session computes small cases first, one its source poses as open flagged as
a research question. When the call fails, the statement goes up as before.
Backtest on 24 past items (2 November): of 12 the frontier settled, none was
called a crux and 2 `posed_open`; of 12 returned as open, 5 cruxes, 5
`posed_open`, 1 suspected false.
"""

from __future__ import annotations

from typing import Any, Callable

VERDICTS = ("worth_it", "open_crux", "posed_open", "likely_false")

SYSTEM = """You triage statements for a research system that proves theorems in Lean.
Cheap agents tried a statement and failed; before it goes to an expensive frontier
model, say whether that model should spend hours on it. Answer by calling `submit`.

- `posed_open`: the source does not prove this; it poses it as open (a question, a
  conjecture, "we do not know", future work), or it is a stronger claim than the
  source proves. The statement's provenance may claim otherwise; read the source.
- `open_crux`: it serves an open problem (shown) and is, as stated, essentially that
  problem or its unresolved core: settling it would settle the open problem, or the
  remaining difficulty of the open problem sits in it. A strict special case that is
  plausibly within reach (small parameters, an extra hypothesis that removes the hard
  part) is NOT a crux.
- `likely_false`: there is a concrete reason to suspect it fails (a small case you can
  check in your head, a hypothesis that is clearly missing).
- `worth_it`: anything else: a known result, a lemma of a proof the source gives, a
  special case within reach. When unsure, `worth_it` -- a wrong park costs more than a
  wasted session.
"""

SCHEMA = {
    "type": "object",
    "properties": {
        "verdict": {"type": "string", "enum": list(VERDICTS)},
        "reason": {"type": "string", "description": "one or two sentences, citing the source or the open problem"},
    },
    "required": ["verdict", "reason"],
}


class HandUpTriage:
    name = "handup_triage"

    def __init__(self, cfg, spec, llm, log: Callable[[str], None] | None = None):
        self.cfg, self.spec, self.llm = cfg, spec, llm
        self.log = log or (lambda m: None)

    def judge(self, *, statement: str, informal: str, provenance: str, source: str,
              open_problem: str = "", tried: str = "") -> tuple[str, str]:
        """(verdict, reason); ("worth_it", why) when the call fails."""
        parts = [f"## The statement\n\n{informal.strip()}\n\n```lean\n{statement.strip()}\n```",
                 f"Provenance claimed: {provenance or 'unknown'}"]
        if source:
            parts.append(f"Source: {source.strip()[:1500]}")
        if open_problem:
            parts.append(f"## The open problem it serves\n\n{open_problem.strip()[:2500]}")
        if tried:
            parts.append(f"## What the agents tried\n\n{tried.strip()[:1500]}")
        messages: list[dict[str, Any]] = [{"role": "user", "content": "\n\n".join(parts)
                                           + "\n\nCall `submit` with your verdict."}]
        tool = {"name": "submit", "description": "Your triage verdict.", "input_schema": SCHEMA}
        try:
            for _ in range(2):
                reply = self.llm.call(spec=self.spec, system=SYSTEM, messages=messages,
                                      tools=[tool], agent=self.name)
                hit = next((tu for tu in reply.tool_uses if tu.name == "submit"), None)
                if hit is not None:
                    d = dict(hit.input)
                    v = str(d.get("verdict", "")).strip()
                    return (v if v in VERDICTS else "worth_it"), str(d.get("reason", "")).strip()
                messages.append({"role": "assistant", "content": reply.message.content})
                messages.append({"role": "user", "content": "Call `submit` now."})
        except Exception as e:
            self.log(f"handup triage: {type(e).__name__}: {e}")
        return "worth_it", "triage unavailable"
