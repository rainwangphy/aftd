"""The scout: the Proposer's daily reading, which keeps the open-problem list.

Every day it

1. **harvests** what appeared on arXiv in the configured categories, plus
   proceedings papers whose arXiv comment names a configured venue
   (`search.feeds`), and drops anything it has read before or that matches
   `scout_avoid`;
2. **screens** the abstracts, a few dozen per call, down to the papers worth a
   full reading (`Screener`);
3. **reads** each of those (`Reader`): the full text goes into the paper corpus,
   the passages where the paper talks about what it leaves open are pulled out
   mechanically, and the agent turns them into list entries -- problems the
   paper *states* (with a verbatim quote, checked against the text) and
   problems it *raises* (with a rationale);
4. rewrites the Markdown export of the list.

It runs on the Proposer's model, and it is the Proposer that later draws on the
list: when its topic comes round, the open entries for that topic are in its
prompt, and a statement that formalizes one is linked back to the entry.

Nothing here touches Lean or the dependency graph. What the scout writes is a
reading list, and the checks on it are the ones that can be made mechanically:
the quote is in the paper, the topic exists, the entry is not already listed.
"""

from __future__ import annotations

import datetime as dt
import re
from typing import Any, Callable

from ..kb import OpenProblems
from ..kb.curriculum import all_topics
from ..kb.open_problems import ORIGINS, quote_in
from ..kb.paper_results import PaperResults
from ..search import Corpus, Retrieval, fetch_arxiv
from ..search.feeds import FeedEntry, cue_count, harvest, open_problem_passages, theorem_passages
from .base import Agent, AgentRun, Tool, ToolOutcome
from .prompts import SCOUT_SYSTEM, SCREENER_SYSTEM
from .referee import Referee, finish
from .tools import literature_tools, retrieval_tools

_STR = {"type": "string"}
_SCORE = {"type": "integer", "minimum": 1, "maximum": 5}


def topics_text(domains: list[str] | None = None) -> str:
    """The curriculum as the scout sees it: one line per topic, by domain."""
    lines, last = [], None
    for dom, t in all_topics():
        if domains and dom.name not in domains:
            continue
        if dom.name != last:
            lines.append(f"[{dom.name}] {dom.title}")
            last = dom.name
        lines.append(f"  {t.name}: {t.title}")
    return "\n".join(lines)


def topic_names() -> set[str]:
    return {t.name for _, t in all_topics()}


# ----------------------------------------------------------------- screening
class Screener(Agent):
    name = "scout"

    def __init__(self, cfg, spec, llm, store, log=None):
        super().__init__(cfg, spec, llm, store, log)
        self._batch: dict[str, FeedEntry] = {}
        self._topics = topic_names()

    def system_prompt(self) -> str:
        return SCREENER_SYSTEM

    def tools(self) -> list[Tool]:
        return [
            Tool(
                "submit_screening",
                "Submit the papers worth a full reading, with the topic each maps "
                "to. Papers you leave out are recorded as screened out.",
                {
                    "type": "object",
                    "properties": {
                        "keep": {
                            "type": "array",
                            "items": {
                                "type": "object",
                                "properties": {
                                    "arxiv_id": _STR,
                                    "topic": {
                                        **_STR,
                                        "description": "a curriculum topic name",
                                    },
                                    "priority": {
                                        **_SCORE,
                                        "description": "5 = read this first",
                                    },
                                    "reason": {
                                        **_STR,
                                        "description": "the open question you expect, in a sentence",
                                    },
                                },
                                "required": ["arxiv_id", "topic", "priority", "reason"],
                            },
                        }
                    },
                    "required": ["keep"],
                },
                self._submit,
            )
        ]

    def _submit(self, a: dict) -> ToolOutcome:
        kept, bad = [], []
        for k in a.get("keep") or []:
            aid = re.sub(r"v\d+$", "", (k.get("arxiv_id") or "").strip())
            if aid not in self._batch:
                bad.append(f"{aid or '?'}: not in this batch")
                continue
            if k.get("topic") not in self._topics:
                bad.append(f"{aid}: unknown topic {k.get('topic')!r}")
                continue
            kept.append({**k, "arxiv_id": aid})
        if bad:
            return ToolOutcome(
                "Fix these and resubmit the whole list:\n" + "\n".join(bad),
                is_error=True,
            )
        return ToolOutcome(f"Kept {len(kept)}.", done=True, result=kept)

    def screen(self, entries: list[FeedEntry], topics: str) -> list[dict[str, Any]]:
        self._batch = {e.arxiv_id: e for e in entries}
        prompt = (
            f"### Curriculum topics\n{topics}\n\n"
            f"### {len(entries)} new paper(s)\n\n"
            + "\n\n".join(e.blurb() for e in entries)
            + "\n\nKeep the ones worth reading in full for open problems "
            "(typically a few out of every few dozen), then call `submit_screening`."
        )
        run = self.run(prompt, max_turns=3)
        return list(run.result or []) if run.ok else []


# ------------------------------------------------------------------- reading
_PROBLEM = {
    "type": "object",
    "properties": {
        "title": {**_STR, "description": "a short descriptive title"},
        "origin": {"type": "string", "enum": list(ORIGINS)},
        "statement": {
            **_STR,
            "description": "the precise question, self-contained, every object defined",
        },
        "location": {
            **_STR,
            "description": "where in the paper: `Conjecture 5.2`, `Sec. 7, open question 3`, "
            "or for a proposed entry the result it builds on (`after Thm 4.1`)",
        },
        "quote": {
            **_STR,
            "description": "origin=stated: verbatim excerpt where the paper poses it",
        },
        "rationale": {
            **_STR,
            "description": "origin=proposed: what the paper proves, what it leaves "
            "open, why this is open and worth it. Optional context for stated ones.",
        },
        "topic": {**_STR, "description": "a curriculum topic name"},
        "tractability": {**_SCORE, "description": "1 famous and hard .. 5 a day's work"},
        "interest": {**_SCORE, "description": "1 curiosity .. 5 landmark"},
        "formalization": {
            **_STR,
            "description": "how it would be stated in Lean: Mathlib notions, what "
            "needs defining, whether small cases are decidable by computation",
        },
    },
    "required": [
        "title",
        "origin",
        "statement",
        "location",
        "topic",
        "tractability",
        "interest",
        "formalization",
    ],
}

_RESULT = {
    "type": "object",
    "properties": {
        "title": {**_STR, "description": "a short descriptive title"},
        "statement": {
            **_STR,
            "description": "the theorem as proved, self-contained, every object defined, "
            "every hypothesis kept",
        },
        "location": {**_STR, "description": "where in the paper: `Theorem 3.2`, `Lemma 4.1`"},
        "quote": {**_STR, "description": "verbatim excerpt of the paper's statement of it"},
        "proof_sketch": {
            **_STR,
            "description": "the paper's argument, step by step, as a prover would follow it",
        },
        "topic": {**_STR, "description": "a curriculum topic name"},
        "tractability": {**_SCORE, "description": "1 a large library away .. 5 a day's work"},
        "interest": {**_SCORE, "description": "1 a side remark .. 5 the paper's main result"},
        "formalization": {
            **_STR,
            "description": "how it would be stated in Lean: Mathlib notions, what needs defining",
        },
    },
    "required": ["title", "statement", "location", "quote", "proof_sketch", "topic",
                 "tractability", "interest", "formalization"],
}
# Proven results recorded per paper: its main theorem and one or two others.
MAX_RESULTS = 3


class Reader(Agent):
    name = "scout"

    def __init__(
        self,
        cfg,
        spec,
        llm,
        store,
        problems: OpenProblems,
        corpus: Corpus,
        retrieval: Retrieval | None = None,
        log=None,
        results: PaperResults | None = None,
    ):
        super().__init__(cfg, spec, llm, store, log)
        self.problems = problems
        self.results = results
        self.corpus = corpus
        self.retrieval = retrieval
        self._topics = topic_names()
        self._paper: FeedEntry | None = None
        self._text = ""
        self._added: list[int] = []
        self._resolved: list[int] = []
        self._results: list[int] = []
        self._proposed = 0

    def system_prompt(self) -> str:
        return SCOUT_SYSTEM

    def tools(self) -> list[Tool]:
        tools = [
            t
            for t in literature_tools(self.corpus, allow_fetch=False)
            if t.name in ("paper_read", "paper_search")
        ]
        if self.retrieval is not None:
            tools += [
                t
                for t in retrieval_tools(self.retrieval)
                if t.name in ("kb_search", "mathlib_find_decl", "mathlib_grep")
            ]
        tools += [
            Tool(
                "problems_search",
                "Search the open-problem list (titles, statements, sources) for "
                "entries sharing words with the query. Check before adding one.",
                {
                    "type": "object",
                    "properties": {"query": _STR},
                    "required": ["query"],
                },
                self._search,
            ),
            Tool(
                "submit_open_problems",
                "Add this paper's open problems to the list, the results it proves "
                "that are worth formalizing, and report entries it settles. Valid "
                "entries are saved immediately; refused ones come back with the "
                "reason, and you resubmit only those. Empty lists with a `note` are "
                "a valid outcome.",
                {
                    "type": "object",
                    "properties": {
                        "problems": {"type": "array", "items": _PROBLEM},
                        "results": {"type": "array", "items": _RESULT},
                        "resolves": {
                            "type": "array",
                            "items": {
                                "type": "object",
                                "properties": {
                                    "id": {**_STR, "description": "e.g. OP-12"},
                                    "quote": {
                                        **_STR,
                                        "description": "verbatim, where the paper settles it",
                                    },
                                    "note": _STR,
                                },
                                "required": ["id", "quote"],
                            },
                        },
                        "note": {**_STR, "description": "one line on this paper"},
                    },
                    "required": ["problems"],
                },
                self._submit,
            ),
        ]
        return tools

    # ------------------------------------------------------------------ tools
    def _search(self, a: dict) -> ToolOutcome:
        hits = self.problems.search(a.get("query", ""), limit=15)
        if not hits:
            return ToolOutcome("No entry on the list shares words with that query.")
        return ToolOutcome(
            "\n".join(
                f"{p.one_line()} [{self.problems.effective_status(p)}]\n    {p.statement[:240]}"
                for p in hits
            )
        )

    def _refusal(self, it: dict) -> str:
        origin = it.get("origin")
        if origin not in ORIGINS:
            return f"origin must be one of {ORIGINS}"
        if it.get("topic") not in self._topics:
            return f"unknown topic {it.get('topic')!r}; use a curriculum topic name"
        if len((it.get("statement") or "").split()) < 12:
            return (
                "the statement is too short to formalize from. Define the objects "
                "and make every quantifier explicit."
            )
        if origin == "stated":
            quote = (it.get("quote") or "").strip()
            if not quote:
                return "a stated problem needs `quote`: the paper's own words"
            if not quote_in(quote, self._text):
                return (
                    "the quote does not occur in the paper (checked ignoring case, "
                    "punctuation and spacing; it needs at least six words). Copy a "
                    "sentence from the passage instead of paraphrasing it -- or, if "
                    "the paper does not actually pose this, make it `proposed` and "
                    "give a rationale."
                )
        else:
            if len((it.get("rationale") or "").split()) < 15:
                return (
                    "a proposed problem needs a `rationale`: what the paper proves, "
                    "what it leaves open, and why this is open rather than settled"
                )
            if self._proposed >= 2:
                return "at most two proposed problems per paper; keep the best two"
        dup = self.problems.duplicate_of(
            title=it.get("title", ""),
            source=self._source,
            location=it.get("location", ""),
        )
        if dup is not None:
            return f"already on the list as {dup.ref} ({dup.title}); not added again"
        return ""

    def _result_refusal(self, it: dict) -> str:
        if it.get("topic") not in self._topics:
            return f"unknown topic {it.get('topic')!r}; use a curriculum topic name"
        if len((it.get("statement") or "").split()) < 12:
            return "the statement is too short to formalize from: define the objects, keep every hypothesis"
        if not (it.get("location") or "").strip():
            return "a result needs `location`: the theorem's number in the paper"
        if not quote_in(it.get("quote") or "", self._text):
            return ("the quote does not occur in the paper (checked ignoring case, punctuation "
                    "and spacing; it needs at least six words). Copy the theorem's statement.")
        if len((it.get("proof_sketch") or "").split()) < 20:
            return "a result needs `proof_sketch`: the paper's argument, step by step"
        if len(self._results) >= MAX_RESULTS:
            return f"at most {MAX_RESULTS} results per paper; keep the best"
        dup = self.results.duplicate_of(title=it.get("title", ""), source=self._source,
                                        location=it.get("location", ""))
        if dup is not None:
            return f"already recorded as {dup.ref} ({dup.title}); not added again"
        return ""

    @property
    def _source(self) -> str:
        return f"arXiv:{self._paper.arxiv_id}" if self._paper else ""

    def _submit(self, a: dict) -> ToolOutcome:
        added, refused, resolved = [], [], []
        for it in a.get("problems") or []:
            why = self._refusal(it)
            if why:
                refused.append(f"{it.get('title', '?')}: {why}")
                continue
            p = self.problems.add(
                title=it["title"],
                statement=it["statement"],
                origin=it["origin"],
                source=self._source,
                source_title=self._paper.title if self._paper else "",
                location=it.get("location", ""),
                quote=it.get("quote", "") if it["origin"] == "stated" else "",
                rationale=it.get("rationale", ""),
                topic=it["topic"],
                tractability=it.get("tractability", 3),
                interest=it.get("interest", 3),
                formalization=it.get("formalization", ""),
                found_by="scout",
                meta={"via": self._paper.via if self._paper else []},
            )
            if it["origin"] == "proposed":
                self._proposed += 1
            self._added.append(p.id)
            added.append(p.ref)
            self.store.log("scout", "problem_added", None, id=p.id, title=p.title,
                           source=p.source, origin=p.origin, topic=p.topic)
        recorded = []
        for it in a.get("results") or [] if self.results is not None else []:
            why = self._result_refusal(it)
            if why:
                refused.append(f"result {it.get('title', '?')}: {why}")
                continue
            r = self.results.add(
                title=it["title"], statement=it["statement"], source=self._source,
                source_title=self._paper.title if self._paper else "",
                location=it["location"], quote=it["quote"], proof_sketch=it["proof_sketch"],
                topic=it["topic"], tractability=it.get("tractability", 3),
                interest=it.get("interest", 3), formalization=it.get("formalization", ""),
                found_by="scout", meta={"via": self._paper.via if self._paper else []},
            )
            self._results.append(r.id)
            recorded.append(r.ref)
            self.store.log("scout", "result_added", None, id=r.id, title=r.title,
                           source=r.source, topic=r.topic)
        for r in a.get("resolves") or []:
            p = self.problems.get(r.get("id", ""))
            if p is None:
                refused.append(f"resolves {r.get('id')}: no such entry")
                continue
            if not quote_in(r.get("quote", ""), self._text):
                refused.append(
                    f"resolves {p.ref}: the quote does not occur in the paper; copy "
                    f"the sentence where it settles the problem"
                )
                continue
            # A claim in a paper, recorded as one. Only a Lean proof settles an
            # entry here; this just stops the Proposer spending effort on it.
            self.problems.set_status(
                p.id,
                "reported_solved",
                f"{self._source}: \"{r['quote'].strip()}\" {r.get('note', '')}".strip(),
            )
            self._resolved.append(p.id)
            resolved.append(p.ref)
            self.store.log("scout", "problem_reported_solved", None, id=p.id,
                           source=self._source)
        lines = []
        if added:
            lines.append(f"Added {', '.join(added)}.")
        if recorded:
            lines.append(f"Recorded results {', '.join(recorded)}.")
        if resolved:
            lines.append(f"Marked reported-solved: {', '.join(resolved)}.")
        if refused:
            lines.append("Refused (resubmit only these, fixed):")
            lines += [f"  {x}" for x in refused]
        if not (added or recorded or resolved or refused):
            lines.append("Nothing added. " + (a.get("note") or ""))
        result = {"added": list(self._added), "resolved": list(self._resolved),
                  "note": a.get("note", "")}
        return ToolOutcome("\n".join(lines), done=not refused, result=result)

    # ----------------------------------------------------------------- driver
    def read(self, paper: FeedEntry, text: str, corpus_path: str, topics: str,
             hint: str = "") -> AgentRun:
        self._paper, self._text = paper, text
        self._added, self._resolved, self._results, self._proposed = [], [], [], 0
        passages = open_problem_passages(text, limit=self.cfg.scout_passage_chars)
        theorems = theorem_passages(text) if self.results is not None else ""
        nearby = self.problems.all(status=["open", "formalized"],
                                   topic=(hint.split(":", 1)[0] or None))
        existing = "\n".join(p.one_line() for p in nearby[-40:]) or "(none yet)"
        prompt = f"""\
### The paper
arXiv:{paper.arxiv_id} -- {paper.title}
Categories: {", ".join(paper.categories)}{f"; comment: {paper.comment}" if paper.comment else ""}
Saved in the corpus as `{corpus_path}` ({text.count(chr(10)) + 1} lines). To
see a definition or theorem a passage relies on, `paper_search` for it with
`path_glob` set to that file, then `paper_read` around the hit -- do not page
through the whole paper, and never through its references.
{f"Screening note: {hint}" if hint else ""}

### Abstract
{paper.abstract}

### Passages where it talks about what it leaves open
{passages or "(none found mechanically -- the paper may still leave questions open; check its conclusion with `paper_search`)"}
{f"""
### Its first theorems, with the start of their proofs
{theorems}
""" if theorems else ""}
### Curriculum topics
{topics}

### Entries already on the list in this topic
{existing}

Add this paper's open problems to the list -- the ones it states, and at most
two you raise yourself -- and up to {MAX_RESULTS} results it proves that are
worth formalizing (`results`: its main theorem first, when its objects and its
proof are within reach), then call `submit_open_problems`.
"""
        return self.run(prompt, max_turns=self.cfg.scout_max_turns)


# What the Referee is told about the scout's own questions. Its prompt is
# written for the Proposer's pitches; these differ in where they come from.
RAISED_CONTEXT = """\
These candidates are not a proposer's pitches: each is a question a reader
raised from one paper, after one of its results (the `baseline`). The paper
does not pose it, and no `axis` is given -- set `axis_ok` true. Only the
questions you score well go on the open-problem list, to be stated in Lean and
worked on.

Two failures are common in such questions. Score them down and say so in
`comment`:
* A guess that a search over small instances would settle -- all graphs on a
  few vertices, n up to 6, small matrices -- especially one the reader's own
  rationale already doubts. If small cases look likely to refute it, its
  significance and depth are at most 2; name the cases to check.
* A question quantified more widely than the paper's interest -- "for all
  n >= 3" when the paper's theorems need n large, or a parity -- so that a
  degenerate small case answers it. Its tractability is at most 2; say the
  range on which it means something.
"""


# ------------------------------------------------------------------- driver
class Scout:
    """Harvest, screen, read, export. One call to `run` is one day's reading."""

    def __init__(self, cfg, store, llm, *, corpus: Corpus | None = None,
                 retrieval: Retrieval | None = None,
                 log: Callable[[str], None] | None = None,
                 fetch: Callable[..., Any] = fetch_arxiv,
                 feed: Callable[..., list[FeedEntry]] = harvest,
                 referee: Referee | None = None):
        self.cfg = cfg
        self.store = store
        self.llm = llm
        self.corpus = corpus or Corpus(cfg.papers_dir)
        self.retrieval = retrieval
        self.log = log or (lambda m: print(m, flush=True))
        self.problems = OpenProblems(store)
        self.results = PaperResults(store)
        self.spec = cfg.scout or cfg.proposer
        self._fetch = fetch
        self._feed = feed
        self.referee = referee or (Referee(cfg, cfg.referee or cfg.verifier, llm, self.log)
                                   if cfg.scout_referee else None)

    def _avoided(self, e: FeedEntry) -> str:
        hay = f"{e.title}\n{e.abstract}\n{e.comment}"
        for pat in self.cfg.scout_avoid:
            if re.search(pat, hay, re.IGNORECASE):
                return pat
        return ""

    def candidates(self, *, since: dt.date, until: dt.date) -> list[FeedEntry]:
        entries = self._feed(
            categories=self.cfg.scout_categories,
            venues=self.cfg.scout_venues,
            since=since,
            until=until,
            limit=self.cfg.scout_harvest_limit,
            log=self.log,
        )
        fresh = []
        for e in entries:
            if self.problems.seen(e.arxiv_id):
                continue
            pat = self._avoided(e)
            if pat:
                self.problems.record_paper(e.arxiv_id, verdict="skipped",
                                           note=f"matches scout_avoid /{pat}/",
                                           **_paper_fields(e))
                continue
            fresh.append(e)
        return fresh

    def screen(self, entries: list[FeedEntry]) -> list[tuple[FeedEntry, dict]]:
        topics = topics_text()
        by_id = {e.arxiv_id: e for e in entries}
        kept: list[tuple[FeedEntry, dict]] = []
        size = max(1, self.cfg.scout_screen_batch)
        for i in range(0, len(entries), size):
            batch = entries[i : i + size]
            picks = Screener(self.cfg, self.spec, self.llm, self.store, self.log).screen(
                batch, topics
            )
            chosen = {p["arxiv_id"] for p in picks}
            for p in picks:
                kept.append((by_id[p["arxiv_id"]], p))
            for e in batch:
                if e.arxiv_id not in chosen:
                    self.problems.record_paper(e.arxiv_id, verdict="screened_out",
                                               **_paper_fields(e))
            self.log(f"  scout: screened {len(batch)}, kept {len(picks)}")
        kept.sort(key=lambda x: -int(x[1].get("priority", 3)))
        return kept

    def read(self, entry: FeedEntry, pick: dict | None = None,
             paper: Any = None) -> dict[str, Any]:
        """Fetch one paper, save it to the corpus, and turn it into list entries."""
        try:
            meta = ((entry.title, entry.authors, entry.abstract)
                    if entry.title and entry.abstract else None)
            paper = paper or self._fetch(entry.arxiv_id, meta=meta)
        except Exception as e:
            self.problems.record_paper(entry.arxiv_id, verdict="error",
                                       note=f"fetch failed: {e}", **_paper_fields(entry))
            self.log(f"  scout: {entry.arxiv_id}: fetch failed: {e}")
            return {"arxiv_id": entry.arxiv_id, "error": str(e)}
        topic = (pick or {}).get("topic", "")
        dest = self.corpus.add_text(
            paper.text,
            slug=f"{paper.arxiv_id}-{paper.title}",
            subdir="scout",
            title=paper.title,
            authors=paper.authors,
            source=f"arXiv:{paper.arxiv_id}",
            url=f"https://arxiv.org/abs/{paper.arxiv_id}",
            topics=topic,
        )
        rel = str(dest.relative_to(self.corpus.root))
        hint = f"{topic}: {pick.get('reason', '')}" if pick else ""
        reader = Reader(self.cfg, self.spec, self.llm, self.store, self.problems,
                        self.corpus, self.retrieval, self.log, results=self.results)
        run = reader.read(entry, paper.text, rel, topics_text(), hint=hint)
        added = reader._added
        self.referee_raised(added)
        self.problems.record_paper(
            entry.arxiv_id,
            verdict="read" if run.ok else "read_incomplete",
            n_problems=len(added),
            note=((run.result or {}).get("note") or run.reason or "")
            + ("" if paper.body else " [abstract only]"),
            **_paper_fields(entry),
        )
        self.log(
            f"  scout: {entry.arxiv_id} {entry.title[:60]!r}: "
            f"{len(added)} problem(s), {len(reader._results)} result(s), "
            f"{cue_count(paper.text)} cue(s), {run.turns} turns"
        )
        return {"arxiv_id": entry.arxiv_id, "added": added, "results": reader._results,
                "resolved": reader._resolved, "ok": run.ok}

    def referee_raised(self, ids: list[int]) -> None:
        """The Referee's reviews of the problems the scout raised itself.

        A problem a paper states has its quote for credentials; one the scout
        raises has only its reader's judgement, on a cheap model, and the
        stating pass takes it up all the same. So it is scored like the
        Proposer's questions, and one that is vetoed or below the bar is
        dropped, with the review as the reason.
        """
        raised = [p for p in (self.problems.get(i) for i in ids) if p and p.origin == "proposed"]
        if not raised or self.referee is None:
            return
        reviews = self.referee.score(
            topic=raised[0].topic, context=RAISED_CONTEXT,
            candidates=[{"name": p.ref, "informal": p.statement, "rationale": p.rationale,
                         "baseline": f"{p.location} of {p.source}".strip(),
                         "axis": "raised by a reader", "source": f"{p.source} {p.source_title}"}
                        for p in raised])
        weights = getattr(self.cfg, "question_weights", None)
        for p, r in zip(raised, reviews):
            if r.error:
                self.log(f"  scout: {p.ref} not scored ({r.error}); kept")
                continue
            r.axis_ok = True
            finish(r, weights)
            self.problems.update_meta(p.id, referee=r.to_meta())
            self.store.log("referee", "review", None, name=p.ref, topic=p.topic, **r.to_meta())
            if r.veto or r.score < self.cfg.question_min_score:
                why = f"vetoed ({r.veto})" if r.veto else f"scored {r.score:.2f}"
                self.problems.set_status(p.id, "dropped", f"referee: {why} -- {r.comment}")
                self.log(f"  scout: {p.ref} dropped by the referee: {why}")
            else:
                self.log(f"  scout: {p.ref} kept by the referee ({r.score:.2f})")

    def run(self, *, since: dt.date | None = None, until: dt.date | None = None,
            max_papers: int | None = None, dry_run: bool = False) -> dict[str, Any]:
        until = until or dt.date.today()
        since = since or until - dt.timedelta(days=self.cfg.scout_lookback_days)
        self.log(f"scout: reading {since} .. {until}")
        fresh = self.candidates(since=since, until=until)
        self.log(f"  scout: {len(fresh)} unread paper(s)")
        if dry_run:
            return {"since": str(since), "until": str(until),
                    "candidates": [e.arxiv_id for e in fresh]}
        kept = self.screen(fresh) if fresh else []
        cap = self.cfg.scout_max_papers if max_papers is None else max_papers
        # Papers past the cap are left unrecorded on purpose: they are still in
        # the look-back window tomorrow and get another chance then.
        reads = [self.read(e, p) for e, p in kept[:cap]]
        summary = {
            "since": str(since),
            "until": str(until),
            "harvested": len(fresh),
            "kept": len(kept),
            "read": len(reads),
            "added": sum(len(r.get("added", [])) for r in reads),
            "results": sum(len(r.get("results", [])) for r in reads),
            "resolved": sum(len(r.get("resolved", [])) for r in reads),
        }
        self.store.log("scout", "scout_run", None, **summary)
        self.export()
        self.log(
            f"scout: {summary['added']} new open problem(s) and {summary['results']} result(s) "
            f"to formalize from {summary['read']} paper(s); {summary['resolved']} marked "
            f"reported-solved"
        )
        return summary

    def export(self) -> None:
        path = self.cfg.open_problems_md
        if not path:
            return
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(self.problems.markdown())


def _paper_fields(e: FeedEntry) -> dict[str, str]:
    return {
        "title": e.title,
        "authors": e.authors,
        "categories": ",".join(e.categories),
        "published": e.published,
        "comment": e.comment,
        "via": ",".join(e.via),
    }


def last_scout_run(store) -> float:
    """When the scout last finished a day's reading (epoch seconds), or 0."""
    row = store.conn.execute(
        "SELECT MAX(ts) FROM events WHERE agent='scout' AND kind='scout_run'"
    ).fetchone()
    return float(row[0] or 0)


def entry_from_arxiv(paper: Any) -> FeedEntry:
    """A feed entry for a paper named by hand rather than found in a feed."""
    return FeedEntry(
        arxiv_id=paper.arxiv_id,
        title=paper.title,
        authors=paper.authors,
        abstract=paper.abstract,
        published="",
        via=["manual"],
    )
