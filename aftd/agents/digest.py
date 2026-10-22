"""The day in brief: a few sentences at the top of the day's News entry.

On a day without a research-level result the entry was a count and a list of
names, the helper lemmas among them, and a reader could not tell what had
moved. The digest says it in prose: what the day's papers were about, which
open-problem entries gained a partial result or a refutation, what a research
thread reached, which published theorems were formalized.

*Built from the day's record.* `Daily.news_entry` gathers the material in
code (the papers read, the entries listed with their origin, the results by
kind); the model writes the prose only. *Checked before it is used.*
`check_digest` refuses one that runs long, names a declaration or an arXiv
number outside the material, claims priority or importance, or says a paper
asks, raises or poses something (a question proposed here is not the paper's:
OP-203); a second model call reads it against the material. A digest that
does not pass is left out and the entry keeps its plain opening line.
"""

from __future__ import annotations

import re

from ..config import Config
from ..kb import Store
from .base import Agent, Tool, ToolOutcome
from .blog import BlogReviewer
from .interpreter import interpreter_spec
from .prompts import DIGEST_REVIEW_SYSTEM, DIGEST_SYSTEM
from .weekly import _ARXIV, _HYPE

MAX_WORDS = 140
ROUNDS = 3
_DECL = re.compile(r"`([^`\s]+)`")
# Whose question it is: the material says, the prose does not guess.
_POSES = re.compile(r"\b(asks?|asked|raises?|raised|poses?|posed)\b", re.I)
_SCHEMA = {
    "type": "object",
    "properties": {"summary": {"type": "string",
                               "description": "three to five sentences, plain text"}},
    "required": ["summary"],
}


def check_digest(text: str, names: set[str], arxiv: set[str]) -> list[str]:
    issues = []
    words = len(text.split())
    if not words:
        return ["the summary is empty"]
    if words > MAX_WORDS:
        issues.append(f"{words} words: at most {MAX_WORDS}")
    if "\n" in text.strip():
        issues.append("one paragraph, no line breaks or lists")
    if bad := sorted({x for x in _DECL.findall(text) if x not in names}):
        issues.append("declarations not in the material: " + ", ".join(bad))
    if bad := sorted({x for x in _ARXIV.findall(text) if x not in arxiv}):
        issues.append("arXiv numbers not in the material: " + ", ".join(bad))
    if hype := sorted({x.lower() for x in _HYPE.findall(text)}):
        issues.append("claims of priority or importance (" + ", ".join(hype)
                      + "): say what was shown, not how notable it is")
    if poses := sorted({x.lower() for x in _POSES.findall(text)}):
        issues.append("do not say who asks a question (" + ", ".join(poses) + "): call it "
                      "the list entry OP-n, or a question proposed here when the material "
                      "says so")
    return issues


class DigestReviewer(BlogReviewer):
    name = "digest_review"

    def system_prompt(self) -> str:
        return DIGEST_REVIEW_SYSTEM

    def review_text(self, text: str, material: str) -> list[str]:
        self._corpus, self._found = material, []
        self.run("### The summary\n\n" + text + "\n\n### The material\n\n" + material,
                 max_turns=3)
        return [f"review: {' '.join(str(p.get('problem', '')).split())} -- the material "
                f"says: \"{' '.join(str(p.get('quote', '')).split())}\"" for p in self._found]


class DigestWriter(Agent):
    """Writes the day's summary from its material."""

    name = "digest"

    def __init__(self, cfg: Config, llm, store: Store, *, log=None):
        super().__init__(cfg, interpreter_spec(cfg), llm, store, log=log)
        self._material, self._names, self._arxiv = "", set(), set()
        self._text, self._rounds, self._ok = "", 0, False

    def system_prompt(self) -> str:
        return DIGEST_SYSTEM

    def tools(self) -> list[Tool]:
        return [Tool("submit_summary", "Submit the summary. It is checked mechanically "
                     "(length, names, arXiv numbers, no claims of priority, no saying who "
                     "asks a question) and then read against the material; a refused one "
                     "comes back with every reason.", _SCHEMA, self._submit)]

    def _submit(self, a: dict) -> ToolOutcome:
        self._rounds += 1
        text = " ".join(str(a.get("summary") or "").split())
        issues = check_digest(text, self._names, self._arxiv)
        if not issues and self.cfg.weekly_review:
            issues = DigestReviewer(self.cfg, self.llm, self.store,
                                    log=self.log).review_text(text, self._material)
        if not issues:
            self._text, self._ok = text, True
            return ToolOutcome("Accepted.", done=True)
        self.log(f"digest: submission {self._rounds} failed {len(issues)} check(s)")
        if self._rounds >= ROUNDS:
            return ToolOutcome("Recorded with unresolved issues.", done=True)
        return ToolOutcome("Refused -- the summary failed these checks:\n"
                           + "\n".join(f"- {x}" for x in issues)
                           + "\n\nFix all of them and call `submit_summary` again.",
                           is_error=True)

    def write(self, material: str, names: set[str], arxiv: set[str]) -> str:
        """The checked summary, or "" when none passed."""
        self._material, self._names, self._arxiv = material, names, arxiv
        self.run(material, max_turns=ROUNDS + 2)
        return self._text if self._ok else ""
