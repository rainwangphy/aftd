"""The daily run: read new papers, pose their problems in Lean, prove, explain, publish.

    aftd daily                      # the whole day
    aftd daily --no-publish         # everything but the commit and the site

One run is one day of the machine's research cycle, and each agent does the
part it does in the main loop:

1. **read** -- the scout (the Proposer's reading) goes through the day's arXiv
   papers and proceedings and adds their open problems to the list;
2. **pose** -- the Proposer turns the most promising unformalized entries into
   Lean (the problem as posed, linked to its entry, and the partial results
   beneath it), each through the round trip. New questions are posed by the
   daily Claude Code run, and the Proposer pitches more from the knowledge
   base for it to review (kb/candidates.py). Unproved statements
   are knowledge-base entries like any other, marked unproved;
3. **triage** -- the Manager reviews the new statements and rejects the
   unfaithful or worthless ones before anyone spends a proof attempt on them;
4. **prove** -- the Prover takes statements from the whole ready queue (today's
   first, then the one that brings the most valuable goal closest to done,
   `kb/priority.py`) and the lemmas the Manager splits them into, until the day's
   budget is spent. Nothing is marked proved that Lean did not accept; what is
   left over stays in the knowledge base as unproved and is picked up again;
5. **explain** -- the Interpreter writes the explanation of every theorem
   proved today, then a research blog draft for each research-level result
   without a post (agents/blog.py), which waits for Claude Code's review;
6. **publish** -- a News entry for the day, a commit of exactly the files the
   run produced, and `scripts/publish.py --push`, which redeploys the site;
7. **weekly** -- on a Sunday, once the day is published and explained, the
   Interpreter's report on the week that day ends (on the last day of a month,
   on the month too), committed and published on its own.

While the daemon runs (`aftd/daemon.py`), it does prove, explain, publish and
weekly itself, all day; the daily run then reads, poses and reports.

The scheduler is the same deterministic code as `aftd run`; this module only
decides which nodes the day is about.
"""

from __future__ import annotations

import datetime as dt
import fcntl
import itertools
import json
import os
import re
import shutil
import subprocess
import sys
import threading
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable

from . import gitsync
from .agents.interpreter import Interpreter, interpretable, save_trace
from .agents.scout import Scout
from .config import Config
from .kb import Node
from .kb import day as kbday
from .kb.curriculum import DOMAIN_BY_NAME
from .kb.paper_results import PaperResults
from .kb.research import TIER_RANK, announced, problem_links, results_count, tier_of
from .lean import module_of

NEWS_PATH = Path("platform") / "web" / "news.json"
DONE = ("proved", "rejected", "split")


@dataclass
class DayReport:
    day: str
    papers: list[tuple[str, str]] = field(default_factory=list)  # (arXiv id, title)
    problems_added: list[str] = field(default_factory=list)  # OP refs
    # Of them, AFTD's own questions (origin proposed): the proposing lane's,
    # adopted by the Referee's pass, and Claude Code's.
    questions_adopted: list[str] = field(default_factory=list)  # OP refs
    formalized: dict[str, list[str]] = field(default_factory=dict)  # ref -> nodes
    stated_by_claude: list[str] = field(default_factory=list)  # refs Claude Code stated
    results_stated: dict[str, str] = field(default_factory=dict)  # PR ref -> node
    declined: dict[str, str] = field(default_factory=dict)  # ref -> reason
    posed_from_kb: int = 0  # statements the Proposer drew from the knowledge base
    rejected: list[str] = field(default_factory=list)  # triage
    proved: list[str] = field(default_factory=list)  # theorems, today
    open: list[str] = field(default_factory=list)  # today's theorems, unproved
    explained: list[str] = field(default_factory=list)
    cost: float = 0.0
    stopped: str = ""
    published: str = ""

    def by_whom(self, refs=None) -> str:
        """Who stated the day's list entries (or `refs`), for the log: the
        frontier agents (Claude Code or Codex) or the cheap ones. The News
        does not say."""
        refs = set(self.formalized if refs is None else refs)
        cc = len(set(self.stated_by_claude) & refs)
        return f"the frontier {cc}, the agents {len(refs) - cc}"

    def summary(self) -> str:
        return (
            f"{self.day}: {len(self.papers)} paper(s) read, "
            f"{len(self.problems_added) - len(self.questions_adopted)} problem(s) listed, "
            f"{len(self.questions_adopted)} new question(s) adopted, "
            f"{len(self.formalized)} formalized ({self.by_whom()}), "
            f"{len(self.results_stated)} paper result(s) stated "
            f"({self.by_whom(self.results_stated)}), {self.posed_from_kb} posed from the "
            f"knowledge base, {len(self.proved)} theorem(s) proved, "
            f"{len(self.open)} left open, ${self.cost:.2f}"
            + (f" (stopped: {self.stopped})" if self.stopped else "")
        )


class DirLock:
    """A `mkdir` lock, the convention every session on this machine follows."""

    def __init__(self, path: str, what: str, wait_s: float, log: Callable[[str], None]):
        self.path, self.what, self.wait_s, self.log = path, what, wait_s, log
        self.held = ""

    def acquire(self) -> bool:
        if not self.path:
            return True
        deadline = time.time() + self.wait_s
        said = False
        while True:
            try:
                os.mkdir(self.path)
            except FileExistsError:
                pass
            else:
                Path(self.path, "owner").write_text(
                    f"aftd daily pid {os.getpid()} since {time.strftime('%H:%M')}\n"
                )
                self.held = self.path
                return True
            if time.time() >= deadline:
                return False
            if not said:
                self.log(f"  waiting for the {self.what} ({self.path})")
                said = True
            time.sleep(30)

    def release(self) -> None:
        if self.held:
            shutil.rmtree(self.held, ignore_errors=True)
            self.held = ""


# Said under a day's research-level count, which counts posts, not theorems
# (kb/research.py results_count): the status page and the paper count so too.
ONE_POST = ("Each research-level result is one Research Blog post; theorems that "
            "bear on the same open problem or paper share it.")


def research_head(results: int, theorems: int, whys: list[str]) -> str:
    """The News entry's opening line on its research-level results."""
    if not results:
        return "No research-level result today; the day's work is listed below."
    count = f"{results}" + (f" ({theorems} theorems)" if theorems != results else "")
    return (f"Research-level results today: {count}. " + "; ".join(w.rstrip(".") for w in whys[:6])
            + ("; …" if len(whys) > 6 else "") + ". " + ONE_POST)


def unmark_news(root: Path, day: str, names: list[str]) -> bool:
    """Take `names` out of the research-level results of `day`'s News entry
    (their blog post was dropped): their paragraphs become plain `Proved.`
    ones, and the count and the opening line follow. Edits the entry in
    place, since the day's report cannot be counted again once the day is
    over. True when the entry changed."""
    path = root / NEWS_PATH
    data = json.loads(path.read_text(encoding="utf-8"))
    for e in data["entries"]:
        if e.get("kind") != "daily" or e.get("date") != day:
            continue
        paras = e["body"].split("\n\n")
        tags = tuple(f"Research-level. `{x}`" for x in names)
        hit = [i for i, p in enumerate(paras) if p.startswith(tags)]
        if not hit:
            return False
        for i in hit:
            paras[i] = "Proved." + paras[i].removeprefix("Research-level.").rsplit(" — ", 1)[0]
        whys = [p.rsplit(" — ", 1)[1] for p in paras if p.startswith("Research-level. ")
                and " — " in p]
        m = re.match(r"Daily reading: (\d+) research-level", e["title"])
        counts = e.get("research")
        if isinstance(counts, dict):  # since 27 October: counted in posts, one dropped
            left = max(int(counts.get("results", 0)) - 1, 0) if whys else 0
            counts.update(results=left, theorems=len(whys))
        else:  # before: counted in theorems
            left = max(int(m.group(1)) - len(hit), 0) if m else len(whys)
        e["title"] = re.sub(r"^Daily reading: \d+ research-level",
                            f"Daily reading: {left} research-level", e["title"])
        paras[0] = research_head(left, len(whys) if isinstance(counts, dict) else left, whys)
        e["body"] = "\n\n".join(paras)
        path.write_text(json.dumps(data, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
        return True
    return False



def day_items(store, cfg, day: str, log: Callable[[str], None] = lambda m: None) -> None:
    """Everything Claude Code holds is an item of its inbox (kb/queues.py
    `rebalance`); and the day's research goes to it too: a session on each
    research thread whose turn it is, and posing questions -- one item each,
    not a second while one waits. The scheduler lane runs it once a day."""
    from .kb import queues

    queues.rebalance(store, cfg, day, log=log)
    from .kb.inbox import retry_unsolved
    retry_unsolved(store, cfg, log=log)
    if not cfg.claude_code:
        return
    from .kb.inbox import Inbox
    from .kb.threads import Threads
    inbox = Inbox(store)
    for t in Threads(store).today(cfg.thread_per_day, day=day):
        # A campaign's goal has Codex's sessions and its blueprint; a second line
        # of work on it went case by case (RT-1's k = 15, 10-27), not general.
        if t.goal in (cfg.codex_campaign or []):
            continue
        inbox.add("thread", t.ref, title=t.title or t.goal, from_agent="daily",
                  why="the thread's session for the day")
    # With a proposing lane, its sessions raise the questions and Claude Code
    # reviews them (review_question items); it poses none of its own.
    if not cfg.proposing_lane:
        inbox.add("pose", "pose", title="the day's research questions", from_agent="daily",
                  why="pose questions from the knowledge base and the day's papers")

# Set by `Daily.publish_site` for the publish.py it runs, which then leaves the
# outcome to it; a publish.py run by hand records its own (`record_hand_publish`).
PUBLISH_RECORDED_ENV = "AFTD_PUBLISH_RECORDED"


def publish_outcome(cfg: Config, store, day: str, ok: bool, out: str) -> None:
    """After a push to the site: a failed one goes to Claude Code's inbox,
    urgent, to be repaired that evening (on 22, 27 and 28 October the site
    stopped on its own CI and nobody looked until the user did); one that went
    through closes what waits."""
    if not cfg.claude_code:
        return
    from .kb.inbox import Inbox
    inbox = Inbox(store)
    waiting = [it for it in inbox.items() if it.kind == "publish"]
    if ok:
        for it in waiting:
            inbox.close(it, "done", f"a later publish went through ({day})")
        return
    if waiting:  # one item for the site until it is out, whatever the day
        return
    why = next((ln.strip() for ln in out.splitlines() if "failed" in ln.lower()),
               "see logs/daily.log")
    inbox.add("publish", f"publish-{day}", title=f"the {day} publish failed",
              why=why[:280], tried=out[-1500:], from_agent="daily", urgent=True)


def record_hand_publish(cfg: Config, ok: bool, out: str, now: float | None = None) -> None:
    """A publish.py --push not run by the day's release (by hand, or by Claude
    Code repairing a failed one): its outcome goes in logs/daily.log as the
    release's does, which the status page and the publish check read -- on 28
    October a repaired site still showed the release failed -- and to the inbox."""
    from .daemon import window_day
    from .kb import Store

    now = time.time() if now is None else now
    stamp = time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(now))
    with open(cfg.log_dir / "daily.log", "a") as f:
        f.write(f"=== {stamp} publish by hand (scripts/publish.py --push)\n"
                f"daily: publish {'ok' if ok else 'failed'}\n")
    publish_outcome(cfg, Store(cfg.db_path), window_day(now, cfg.daemon_publish), ok, out)


class Daily:
    def __init__(self, cfg: Config, *, log: Callable[[str], None] | None = None,
                 publish: bool = True, commit: bool = True, scout: bool = True,
                 explain: bool = True, day: str | None = None):
        self.cfg = cfg
        self.log = log or (lambda m: print(m, flush=True))
        self.publish = publish
        self.commit = commit
        self.scout = scout
        self.explain_in_publish = explain
        self.day = day or dt.date.today().isoformat()
        self.report = DayReport(self.day)
        self.root = cfg.root

    # ------------------------------------------------------------- the day
    def run(self, phase: str = "all") -> DayReport:
        """Phases, each its own process when Claude Code drives the day:

        `read`     the scout reads the day's papers into the open-problem list
                   (no Lean); then Claude Code writes the Lean (`aftd add`)
        `prove`    the Proposer's batch from the knowledge base, triage of the
                   agents' statements, rebalancing and formalizing the queue,
                   the Prover over the whole queue, explanations
        `publish`  explanations still missing (unless --no-explain), News,
                   commit, site
        `explain`  explanations still missing, then the site again
        `weekly`   on the last day of a week (of a month), its report, once the
                   day's results and explanations are out; commit, site
        `report`   `logs/daily-<day>.md`: what is waiting to be done
        `machine`  the agents alone: read, formalize, pose, triage, prove, explain
        `all`      machine, then publish (the day without Claude Code)
        """
        from .daemon import daemon_owns

        if daemon_owns(phase, self.cfg):
            self.log(f"daily: the daemon is running and does `{phase}` itself "
                     f"(it proves all day and publishes at {self.cfg.daemon_publish}); nothing done")
            return self.report
        steps = {
            "machine": (True, ["read", "formalize", "pose_from_kb", "triage", "prove", "explain"]),
            "all": (True, ["read", "formalize", "pose_from_kb", "triage", "prove", "explain"]),
            "read": (False, ["read"]),
            # `formalize` here too: Claude Code states the day's papers, and
            # the entries of earlier days would otherwise never be formalized.
            "prove": (True, ["rebalance", "formalize", "pose_from_kb", "triage", "prove", "explain"]),
        }
        if phase in steps:
            lean, names = steps[phase]
            if not self.scout:
                names = [n for n in names if n != "read"]
            if not self.agents([getattr(self, n) for n in names], lean=lean):
                return self.report
        if phase in ("all", "publish") and self.publish:
            self.publish_day()
        if phase == "explain":
            # After a publish run with --no-explain: the explanations follow,
            # then the site again, so slow ones never hold the results back.
            self.open_store()
            self.load_day()
            self.explain_leftovers()
            self.write_blog()
            if self.blog_files and self.commit:
                self._commit([str(p.relative_to(self.root)) for p in self.blog_files],
                             f"Research blog: {len(self.blog_files)} post(s)\n")
            if self.publish and (self.report.explained or self.blog_files):
                self.publish_site()
            self.log(f"daily: explained {len(self.report.explained)} theorem(s)")
        if phase in ("all", "weekly") and self.publish:
            # Last, so the week's material holds the day's own proofs, its
            # News entry and its explanations.
            self.open_store()
            self.write_weekly()
            if self.weekly_files:
                if self.commit:
                    self.commit_reports()
                self.publish_site()
        if phase == "report":
            self.open_store()
            self.load_day()
            self.tally()
            self.log(f"daily: gaps written to {self.write_gaps()}")
        return self.report

    def open_store(self) -> None:
        if getattr(self, "store", None) is None:
            from .kb import OpenProblems, Store

            self.store = Store(self.cfg.db_path)
            self.problems = OpenProblems(self.store)

    def start_day(self) -> None:
        """Where the day begins: recorded by its first phase, read by the rest.

        The publish phase -- a separate process, after Claude Code's part --
        uses it to count the day's work and nobody else's.
        """
        self.open_store()
        recorded = any(
            json.loads(p).get("day") == self.day
            for (p,) in self.store.conn.execute(
                "SELECT payload FROM events WHERE agent='daily' AND kind='daily_start'"
            )
        )
        if not recorded:
            seq0 = self.store.conn.execute(
                "SELECT COALESCE(MAX(proved_seq), 0) FROM nodes"
            ).fetchone()[0]
            self.store.log("daily", "daily_start", None, day=self.day, seq0=seq0,
                           t0=time.time())
        self.load_day()

    def agents(self, steps: list, *, lean: bool) -> bool:
        from .orchestrator import Orchestrator

        self.start_day()
        # Budgets are per phase: this phase's clock, this phase's spending.
        self.phase_t0 = time.time()
        self.proven = set()
        self.orch = None
        try:
            self.orch = Orchestrator(self.cfg, log=self.log)
            self.store = self.orch.store
            self.problems = self.orch.problems
            self.orch.install_signal_handlers()
            if lean:
                self.orch.env.ensure_ready()
                self.log("daily: warming Lean (import Mathlib, ~90s)")
                warm = self.orch.env.elaborate("example : True := trivial")
                if not warm.ok:
                    raise RuntimeError("Lean is not usable:\n" + warm.report())
            for step in steps:
                step()
        finally:
            if self.orch is not None:
                self.orch.env.shutdown()
                self.store.log("daily", "daily_proven", None, day=self.day,
                               ids=sorted(self.proven))
        self.load_day()
        self.tally()
        self.export_list()
        self.log(f"daily: phase done -- {self.report.summary()}")
        self.log(f"daily: gaps written to {self.write_gaps()}")
        return True

    def publish_day(self) -> None:
        self.open_store()
        self.load_day()
        if self.explain_in_publish:
            self.explain_leftovers()
        self.tally()
        self.export_list()
        self.write_news()
        self.write_unsolved()
        self.write_checks()
        if self.commit:
            self.commit_files()
        self.publish_site()
        self.store.log("daily", "daily_run", None, **{
            k: v for k, v in self.report.__dict__.items() if k != "papers"
        }, papers=[a for a, _ in self.report.papers])
        self.log("daily: " + self.report.summary())

    def write_unsolved(self) -> Path:
        """`logs/unsolved-<day>.md`: what even Claude Code could not do today,
        what went back to the agents for a retry, how much is still open."""
        from .kb.inbox import unsolved_report

        lines, summary = unsolved_report(self.store, self.cfg, self.t0)
        out = self.cfg.log_dir / f"unsolved-{self.day}.md"
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text("\n".join([f"# Unsolved, {self.day}", "", summary + ".", ""] + lines) + "\n")
        self.log(f"daily: {summary} ({out.name})")
        return out

    def write_checks(self) -> None:
        """`logs/checks-<day>.md`: what ran today and left nothing behind
        (aftd/checks.py). Never stops the publish."""
        from . import checks

        try:
            out, findings = checks.write(self.cfg, self.store, self.day)
            self.log(f"daily: consistency checks: {len(findings)} problem(s) ({out.name})")
        except Exception as e:
            self.log(f"daily: consistency checks failed: {type(e).__name__}: {e}")

    def load_day(self) -> None:
        """Where the day began, and what its Prover proved, from the event log."""
        starts, proven = [], set()
        for (payload,) in self.store.conn.execute(
            "SELECT payload FROM events WHERE agent='daily' AND kind IN "
            "('daily_start','daily_proven') ORDER BY id"
        ):
            d = json.loads(payload)
            if d.get("day") != self.day:
                continue
            if "seq0" in d:
                starts.append(d)
            proven |= set(d.get("ids") or [])
        if starts:
            self.seq0, self.t0 = starts[0]["seq0"], starts[0]["t0"]
        else:  # published without a machine phase: the day began at midnight
            self.t0 = time.mktime(dt.date.fromisoformat(self.day).timetuple())
            self.seq0 = self.store.conn.execute(
                "SELECT COALESCE(MAX(proved_seq), 0) FROM nodes WHERE updated_at < ?",
                (self.t0,),
            ).fetchone()[0]
        self.proven = getattr(self, "proven", set()) | proven

    def over_budget(self, share: float = 1.0) -> str:
        """Why to stop now, if at all. `share` is the part of the day's budget
        a phase may use: formalizing must leave the Prover its time."""
        if getattr(self, "orch", None) is None:
            return ""
        if self.orch.state.stop:
            return "interrupted"
        cost = self.cfg.daily_cost_usd * share
        if cost and self.orch.state.cost >= cost:
            return f"cost cap ${cost:.2f}"
        hours = self.cfg.daily_hours * share
        start = getattr(self, "phase_t0", self.t0)
        if hours and time.time() - start >= hours * 3600:
            return f"time cap {hours:g}h"
        return ""

    # ---------------------------------------------------------------- steps
    def read(self) -> None:
        before = {p.id for p in self.problems.all()}
        scout = Scout(self.cfg, self.store, self.orch.llm, corpus=self.orch.corpus,
                      retrieval=self.orch.retrieval, log=self.log)
        try:
            scout.run()
        except Exception as e:  # a feed being down is no reason to skip the day
            self.log(f"daily: reading failed: {type(e).__name__}: {e}")
        self.report.problems_added = [
            p.ref for p in self.problems.all() if p.id not in before
        ]
        today = time.time() - 36 * 3600
        self.report.papers = [
            (r["arxiv_id"], r["title"])
            for r in self.problems.papers(200)
            if r["verdict"].startswith("read") and r["scanned_at"] >= today
        ]

    def _paper_path(self, source: str) -> str:
        from .search import Corpus

        aid = source.removeprefix("arXiv:")
        for p in Corpus(self.cfg.papers_dir).papers():
            if p.source == f"arXiv:{aid}":
                return p.path
        return ""

    def rebalance(self) -> None:
        """The day's items for Claude Code's inbox (`day_items`)."""
        day_items(self.store, self.cfg, self.day, self.log)

    def formalize(self) -> None:
        """The queue's next items -- list entries and paper results, most
        promising first -- in Lean. The agents try every one first; what they
        hand up waits in Claude Code's inbox (aftd/kb/inbox.py), not here."""
        from .kb.inbox import Inbox
        inbox = Inbox(self.store)
        floor = self.cfg.daily_formalize_min_tractability
        results = PaperResults(self.store)
        rank = lambda x: (-(x.tractability * x.interest), -x.found_at)  # noqa: E731
        n = self.cfg.daily_formalize
        # The questions adopted from the proposing lane (or the Proposer), at
        # any tractability: they were reviewed, and a hard one, once stated,
        # goes to Codex's deep queue if nobody proves it.
        raised = sorted((p for p in self.problems.formalize_targets(10 ** 6)
                         if p.meta.get("candidate") and inbox.pending("state", p.ref) is None),
                        key=lambda p: p.found_at)
        entries = sorted((p for p in self.problems.formalize_targets(
            10 ** 6, min_tractability=floor)
            if not p.meta.get("candidate") and inbox.pending("state", p.ref) is None), key=rank)
        fresh = time.time() - self.cfg.formalize_result_days * 86400
        k = max(1, self.cfg.formalize_results_per_entry)
        stated = sorted((r for r in results.targets(max_tries=2)
                         if r.tractability >= floor and r.found_at >= fresh
                         and inbox.pending("state", r.ref) is None),
                        key=rank)
        # Taken in turn, each kind most promising first: papers' results score
        # higher and arrive every day, and in one ranking they took every
        # place -- no list entry was stated from 20 to 23 October. A list
        # entry, then `formalize_results_per_entry` paper results.
        chunks = [stated[i:i + k] for i in range(0, len(stated), k)]
        items = raised + [it for e, rs in itertools.zip_longest(entries, chunks)
                          for it in [e, *(rs or [])] if it]

        def one(it) -> bool:
            why = self.over_budget(self.cfg.daily_formalize_share)
            if why:
                self.report.stopped = why
                return False
            if it.ref.startswith("PR-"):
                self._formalize_result(it, results)
            else:
                self._formalize_problem(it)
            return True

        items = items[: self.cfg.daily_formalize]
        # An item is about an hour of model turns and little Lean, and the
        # REPL and the builds take their locks: on 2026-11-03 one at a time
        # stated ~22 a day while ~40 a day came in.
        workers = max(1, min(self.cfg.formalize_workers, len(items)))
        if workers == 1:
            for it in items:
                if not one(it):
                    return
            return
        from concurrent.futures import ThreadPoolExecutor
        with ThreadPoolExecutor(max_workers=workers) as pool:
            for f in [pool.submit(one, it) for it in items]:
                f.result()

    def _stating_args(self, topic_name: str) -> dict:
        topic = next((t for t in self.store.topics() if t["name"] == topic_name), {})
        dom = DOMAIN_BY_NAME.get(topic.get("domain", ""))
        return {"day": self.day, "topic_title": topic.get("title", ""),
                "mathlib_hint": dom.mathlib_hint if dom else ""}

    def _formalize_problem(self, p) -> None:
        p = self.problems.get(p.id) or p
        if self.problems.has_statement(p):
            return  # Claude Code stated it meanwhile
        if time.time() - float(p.meta.get("agents_stating") or 0) < 2 * 3600:
            return  # another lane is stating it
        tries = int(p.meta.get("formalize_tries", 0)) + 1
        # `aftd problems stating start` tells Claude Code which one this is.
        self.problems.update_meta(p.id, formalize_tries=tries, agents_stating=time.time())
        self.log(f"  proposer -> formalize {p.ref}: {p.title[:70]}")
        prop = self.orch._proposer()
        try:
            run = prop.formalize(p, paper_path=self._paper_path(p.source),
                                 **self._stating_args(p.topic))
        except Exception as e:
            self.log(f"  proposer failed on {p.ref}: {type(e).__name__}: {e}")
            return
        finally:
            self.problems.update_meta(p.id, agents_stating=0)
        self.store.log("proposer", "formalize", None, problem=p.id, ok=run.ok,
                       reason=run.reason, result=run.result, turns=run.turns)
        if prop._declined:
            self.problems.update_meta(p.id, unformalizable=True, declined_on=self.day)
            self.problems.set_status(p.id, "open", f"not formalizable: {prop._declined}")
            self.report.declined[p.ref] = prop._declined
            self.log(f"  {p.ref}: declined -- {prop._declined[:120]}")
            self._hand_up_stating(p, f"the agents found it not formalizable: {prop._declined}")
            return
        if prop._escalated:
            self._hand_up_stating(p, prop._escalated["why"], prop._escalated.get("tried", ""))
            return
        linked = [l["node"] for l in (self.problems.get(p.id).links or [])]
        if linked:
            self.report.formalized[p.ref] = linked
        self.log(f"  {p.ref}: {len(linked)} linked statement(s)")
        if not linked and tries >= 2:
            self._hand_up_stating(p, f"{tries} tries, no statement survived the checks",
                                  run.reason or "")

    def _formalize_result(self, r, results: PaperResults) -> None:
        r = results.get(r.id) or r
        if results.effective_status(r) != "open":
            return  # Claude Code stated it meanwhile
        if time.time() - float(r.meta.get("agents_stating") or 0) < 2 * 3600:
            return  # another lane is stating it
        tries = int(r.meta.get("formalize_tries", 0)) + 1
        results.update_meta(r.id, formalize_tries=tries, agents_stating=time.time())
        self.log(f"  proposer -> formalize {r.ref}: {r.title[:70]}")
        prop = self.orch._proposer()
        try:
            run = prop.formalize_result(r, paper_path=self._paper_path(r.source),
                                        **self._stating_args(r.topic))
        except Exception as e:
            self.log(f"  proposer failed on {r.ref}: {type(e).__name__}: {e}")
            return
        finally:
            results.update_meta(r.id, agents_stating=0)
        self.store.log("proposer", "formalize_result", None, paper_result=r.id, ok=run.ok,
                       reason=run.reason, result=run.result, turns=run.turns)
        if prop._declined:
            results.update_meta(r.id, unformalizable=True, declined_on=self.day)
            self.log(f"  {r.ref}: declined -- {prop._declined[:120]}")
            self._hand_up_stating(r, f"the agents found it not formalizable: {prop._declined}")
            return
        if prop._escalated:
            self._hand_up_stating(r, prop._escalated["why"], prop._escalated.get("tried", ""))
            return
        node = (results.get(r.id) or r).node
        if node:
            self.report.results_stated[r.ref] = node
        self.log(f"  {r.ref}: " + (f"stated as {node}" if node else "not stated"))
        if not node and tries >= 2:
            self._hand_up_stating(r, f"{tries} tries, no statement survived the checks",
                                  run.reason or "")

    def _hand_up_stating(self, it, why: str, tried: str = "") -> None:
        """A list entry or paper result the agents could not state goes to Claude
        Code's inbox; without it, it stays as it is, for a person."""
        from .kb.inbox import Inbox
        inbox = Inbox(self.store)
        if not self.cfg.claude_code or inbox.returned("state", it.ref):
            return  # Claude Code had it once: it waits for the next retry
        inbox.add("state", it.ref, title=it.title, why=why, tried=tried,
                              from_agent="proposer", priority=it.tractability * it.interest)
        self.log(f"  {it.ref}: handed up to Claude Code -- {why[:120]}")

    def pose_from_kb(self) -> None:
        """New statements and questions from the knowledge base itself, as `aftd
        run` makes them. The questions the Referee approves go to review
        (kb/candidates.py): Claude Code adopts the good ones into the
        open-problem list, or, without it (`claude_code: false`), they are
        adopted at once.

        More of them on a day that read no paper -- arXiv announces nothing on
        Saturdays and Sundays -- since then they are all the day has that is new.
        """
        batches = self.cfg.daily_kb_proposals
        if not self.papers_read_today():
            batches = max(batches, self.cfg.daily_kb_proposals_no_papers)
            self.log(f"  no paper read today: the Proposer poses {batches} batch(es)")
        for _ in range(batches):
            why = self.over_budget(self.cfg.daily_formalize_share)
            if why:
                self.report.stopped = why
                return
            try:
                self.report.posed_from_kb += self.orch.run_proposer(
                    day=self.day, research=self.cfg.daily_pose_from_frontier)
            except Exception as e:
                self.log(f"  proposer failed: {type(e).__name__}: {e}")

    def papers_read_today(self) -> int:
        return sum(1 for x in self.problems.papers(500)
                   if x["verdict"].startswith("read") and x["scanned_at"] >= self.t0)

    def todays(self) -> list[Node]:
        return kbday.todays(self.store, self.day)

    def triage(self) -> None:
        # Statements Claude Code wrote are not re-reviewed by the agents' model:
        # a weaker reader second-guessing a stronger formalization does harm.
        fresh = [n for n in self.todays()
                 if n.status == "stated" and not n.meta.get("reviewed")
                 and not n.origin.startswith("operator")]
        if not fresh or self.over_budget():
            return
        self.log(f"  manager -> triage {len(fresh)} new statement(s)")
        run = self.orch._manager().triage(fresh, self.orch.coverage_report())
        for n in fresh:
            cur = self.store.get(n.id)
            if cur is None:
                continue
            if cur.status == "rejected":
                self.report.rejected.append(cur.name)
                continue
            self.store.update(cur.id, meta={**cur.meta, "reviewed": True})
        self.store.log("manager", "triage", None, ok=run.ok, result=run.result,
                       reviewed=[n.name for n in fresh])

    def prove(self, tried: dict[str, int] | None = None) -> None:
        """The Prover picks from everything ready, not just today's statements.

        Today's go first, then the scheduler's own order (`ready_to_prove`,
        kb/priority.py: the statement that brings the most valuable goal
        closest to done, fewer failed attempts first). A statement whose budget is spent is parked or
        retired by the usual rules and leaves the queue, so this ends.
        """
        # The daemon passes its own, so a statement is tried at most
        # prover_max_attempts times a day however often it comes round.
        tried = {} if tried is None else tried
        prefetch = self.prefetch_recall()
        try:
            self._prove_queue(tried)
        finally:
            if prefetch is not None:
                prefetch.join(timeout=0)

    def _prove_queue(self, tried: dict[str, int]) -> None:
        while True:
            why = self.over_budget()
            if why:
                self.report.stopped = why
                self.log(f"daily: stopping the proofs ({why})")
                return
            # Claude Code keeps what it judged beyond the agents' Prover.
            ready = [n for n in self.store.ready_to_prove()
                     if tried.get(n.id, 0) < self.cfg.prover_max_attempts
                     and n.meta.get("assigned_prover") != "claude"]
            ready.sort(key=lambda n: n.meta.get("daily") != self.day)
            if not ready:
                return
            node = ready[0]
            tried[node.id] = tried.get(node.id, 0) + 1
            if not self.orch._claim(node):
                continue  # the daemon's other lane took it first
            try:
                self.orch.run_prover(node)
            finally:
                self.orch._release(node)
            if (self.store.get(node.id) or node).status == "proved":
                self.proven.add(node.id)

    def prefetch_recall(self) -> threading.Thread | None:
        """Ask the Recaller, in the background, about the statements the Prover
        will retry today: those it failed on before, in the order the queue
        will reach them. Today's own statements are proved first, which gives
        the answers (1-4 minutes each) time to arrive; the answer goes into the
        statement's prover context (`Memory.prefetched_recall`). A recall that
        fails costs the answer, never the run."""
        n = self.cfg.memory_recall_prefetch
        if not (n and self.cfg.memory_recall):
            return None
        mem = self.memory()

        def failed_before(x: Node) -> bool:
            # From memory, not `attempts`: the counter starts over when a
            # stuck statement is put back in the queue.
            return any(a["outcome"] != "proved" for a in mem.attempts(
                fingerprint=mem.node_fp(x), node_id=x.id, kinds=("prove", "decompose")))

        ready = [x for x in self.store.ready_to_prove()
                 if x.meta.get("assigned_prover") != "claude" and x.meta.get("daily") != self.day
                 and failed_before(x) and not mem.prefetched_recall(x)]
        targets = ready[:n]
        if not targets:
            return None
        self.log(f"daily: asking memory about {len(targets)} statement(s) the Prover will retry")
        cfg, llm, log = self.cfg, self.orch.llm, self.log

        def ask(node: Node) -> None:
            from .agents.recall import MemoryRecall
            from .kb import Store
            from .kb.memory import Memory

            store = Store(cfg.db_path)  # its own connection: this runs beside the Prover
            try:
                after = store.conn.execute(
                    "SELECT COALESCE(MAX(id), 0) FROM attempts WHERE node_id=?",
                    (node.id,)).fetchone()[0]
                q = Memory.PREFETCH_QUESTION.format(name=node.name,
                                                    statement=" ".join(node.statement.split())[:1500])
                rec = MemoryRecall(cfg, store, llm, log=log).ask(q, node=node)
                if rec is not None:
                    store.log("recall", "prefetch", node.id, name=node.name, found=rec.found,
                              answer=rec.answer, cites=rec.cites, after_attempt=after)
            except Exception as e:
                log(f"daily: recall about {node.name} failed: {e}")
            finally:
                store.close()

        def run() -> None:
            from concurrent.futures import ThreadPoolExecutor

            with ThreadPoolExecutor(max_workers=max(1, cfg.memory_recall_prefetch_workers)) as pool:
                list(pool.map(ask, targets))

        t = threading.Thread(target=run, name="recall-prefetch", daemon=True)
        t.start()
        return t

    def made_today(self) -> list[Node]:
        """What Lean accepted today on the daily run's account: what its Prover
        proved, what a daily run posed, today or earlier (`meta.daily`, also
        set by a takeover's `aftd add --daily`, which keeps an earlier day's
        tag), and what the agents inserted already proved (definitions, the
        Manager's lemmas, the Prover's disproofs -- `not_<name>`; the publish
        runs in its own process, so `self.proven` is empty there). A statement posed yesterday and proved today is
        today's: otherwise its module is never committed.

        One rule with the status page's counts (kb/day.py).
        """
        return kbday.made_today(self.store, self.t0, self.seq0, self.proven)

    def proved_today(self) -> list[Node]:
        return [n for n in self.made_today() if n.kind == "theorem"]

    def unexplained(self) -> list[Node]:
        """Today's theorems without an explanation, then earlier days' left
        unexplained: the step runs after the next day has begun, so one stopped
        midway (3 November, 183 of 220) would otherwise never be taken up."""
        todo = [n for n in self.proved_today() if interpretable(n)
                and not n.meta.get("interpretation")]
        since = self.t0 - self.cfg.explain_backlog_days * 86400
        seen = {n.id for n in todo}
        todo += [n for n in kbday.made_today(self.store, since, 0)
                 if n.kind == "theorem" and n.id not in seen and n.updated_at >= since
                 and interpretable(n) and not n.meta.get("interpretation")]
        return todo

    def explain(self) -> None:
        todo = self.unexplained()
        if not todo:
            return
        interp = Interpreter(self.cfg, self.orch.llm, self.store, env=self.orch.env,
                             language=self.cfg.interpreter_language, log=self.log)
        for n in todo:
            if self.over_budget():
                return
            if self.explain_one(interp, self.store, n):
                self.report.explained.append(n.name)

    def explain_one(self, interp: Interpreter, store, n: Node) -> bool:
        """Explain `n` and keep the explanation, with Lean's goals at each tactic
        for the site's proof stepper. False if the interpreter failed, or if
        another process (`aftd interpret`) explained it since the list was made."""
        n = store.get(n.id) or n
        if n.meta.get("interpretation"):
            return False
        try:
            it = interp.explain(n)
        except Exception as e:
            self.log(f"  interpreter failed on {n.name}: {e}")
            return False
        cur = store.get(n.id) or n
        store.update(n.id, meta={**cur.meta, "interpretation": it.to_meta()})
        save_trace(store, cur, interp)
        store.log("interpret", "interpretation", n.id, name=n.name, ok=it.ok,
                  grounding=it.grounding)
        return True

    def tally(self) -> None:
        """The day's report, read back from the database, so the publish phase
        counts a takeover's work exactly as the machine's."""
        r = self.report
        today = self.todays()
        names = {n.name for n in today}
        r.papers = [
            (x["arxiv_id"], x["title"]) for x in self.problems.papers(500)
            if x["verdict"].startswith("read") and x["scanned_at"] >= self.t0
        ]
        added = [p for p in self.problems.all() if p.found_at >= self.t0]
        r.problems_added = [p.ref for p in added]
        r.questions_adopted = [p.ref for p in added if p.origin == "proposed"]
        r.formalized = {}
        r.stated_by_claude = []
        r.declined = {}
        origin = {n.name: n.origin for n in today}
        for p in self.problems.all():
            mine = [l["node"] for l in p.links if l.get("node") in names]
            if mine:
                r.formalized[p.ref] = mine
                if any(origin.get(x, "").startswith("operator") for x in mine):
                    r.stated_by_claude.append(p.ref)
            if p.meta.get("declined_on") == self.day:
                r.declined[p.ref] = p.status_note
        r.results_stated = {}
        for x in PaperResults(self.store).all():
            if x.node in names:
                r.results_stated[x.ref] = x.node
                if origin.get(x.node, "").startswith("operator"):
                    r.stated_by_claude.append(x.ref)
        r.posed_from_kb = sum(1 for n in today if n.kind == "theorem"
                              and n.origin == "proposer" and not n.meta.get("open_problem_id"))
        r.rejected = [n.name for n in today if n.status == "rejected"]
        r.proved = [n.name for n in kbday.proved(self.store, self.t0, self.seq0, self.proven)]
        r.open = [n.name for n in today if n.kind == "theorem" and n.status not in DONE]
        r.cost = self.spent_since(self.t0)

    def spent_since(self, t0: float) -> float:
        from .llm import estimate_cost

        return sum(
            estimate_cost(m, i, o, cr, cw)
            for m, i, o, cr, cw in self.store.conn.execute(
                "SELECT model, input_tokens, output_tokens, cache_read, cache_write "
                "FROM usage WHERE ts >= ?", (t0,)
            )
        )

    def explain_leftovers(self) -> None:
        """Explanations for theorems proved after the machine phase (a takeover's)."""
        todo = self.unexplained()
        if not todo:
            return
        compiled = self.build_root()
        workers = max(1, min(self.cfg.explain_workers if compiled
                             else self.cfg.explain_replay_workers, len(todo)))
        self.log(f"daily: explaining {len(todo)} theorem(s) with {workers} worker(s), "
                 + ("from the compiled knowledge base" if compiled
                    else "replaying the knowledge base"))
        pending = list(todo)
        lock = threading.Lock()
        deadline = time.time() + self.cfg.explain_hours * 3600

        def take() -> Node | None:
            with lock:
                return pending.pop(0) if pending and time.time() < deadline else None

        threads = [threading.Thread(target=self._explain_worker,
                                    args=(take, lock, compiled), daemon=True)
                   for _ in range(workers)]
        for t in threads:
            t.start()
        for t in threads:
            # A worker stuck in one theorem is left behind (a daemon thread)
            # half an hour past the cap, so the step still ends.
            t.join(max(0.0, deadline + 1800 - time.time()))
        if pending or any(t.is_alive() for t in threads):
            self.log(f"daily: explain stopped at its time cap ({self.cfg.explain_hours:g}h); "
                     f"{len(pending)} theorem(s) wait for the next explain step")

    def build_root(self) -> bool:
        """Bring the compiled knowledge base up to date: `lake build AFTD`.

        Each module was already built when its proof was accepted, so this is
        usually quick. If it passes, a REPL can `import AFTD` and have every
        proved declaration in a minute instead of replaying them one by one.
        Only the explanations use that environment; nothing is verified in it.
        """
        from .kb import KnowledgeBase
        from .lean.env import _max_map_count

        names = [n.name for n in self.store.nodes(status="proved")]
        # `import AFTD` maps one .olean per module on top of Mathlib's: past
        # vm.max_map_count Lean stops with "failed to read file" (every day
        # from 3 November, at ~13k modules, ten minutes into the build).
        # The workers replay on preload bundles instead, which fit.
        limit = _max_map_count()
        if limit is not None and len(names) > limit - self.cfg.repl_base_maps - self.cfg.repl_map_margin:
            self.log(f"daily: {len(names)} modules would pass vm.max_map_count ({limit}) "
                     "in `import AFTD`; not building the root, explaining by replay")
            return False
        env = KnowledgeBase.open(self.cfg, self.store, log=self.log).env
        try:
            env.ensure_ready()
            env.regenerate_root(names)
            ok, out = env.lake_build(["AFTD"], timeout=self.cfg.explain_build_timeout)
        except Exception as e:
            ok, out = False, f"{type(e).__name__}: {e}"
        finally:
            env.shutdown()
        if not ok:
            self.log("daily: `lake build AFTD` did not pass; explaining by replay\n"
                     + out[-1500:])
        return ok

    def _explain_worker(self, take, lock, compiled: bool) -> None:
        """One explanation worker: its own store connection, REPL and model client."""
        from copy import copy

        from .kb import KnowledgeBase, Store
        from .lean import LeanEnv
        from .llm import make_llm

        store = Store(self.cfg.db_path)
        cfg = copy(self.cfg)
        cfg.workers = 1
        if compiled:
            # The compiled root holds every proved declaration: nothing to replay.
            cfg.prelude_imports = ["AFTD"]
            env = LeanEnv(cfg, committed_log=lambda: [], log=self.log,
                          domain_of=store.domain_of_node)
        else:
            env = KnowledgeBase.open(cfg, store, log=self.log).env
        try:
            env.ensure_ready()
            llm = make_llm(cfg, log=self.log,
                           on_usage=lambda a, m, u: store.record_usage(a, m, u))
            interp = Interpreter(cfg, llm, store, env=env,
                                 language=cfg.interpreter_language, log=self.log)
            while (n := take()) is not None:
                if self.explain_one(interp, store, n):
                    with lock:
                        self.report.explained.append(n.name)
        finally:
            env.shutdown()
            store.close()

    def write_gaps(self) -> Path:
        """What the machine left undone today, for whoever takes over."""
        lines = [f"# Daily gaps, {self.day}", "", self.report.summary(), ""]
        lines += self.threads_section()
        from .kb import queues

        qlines, alerts = queues.section(self.store, self.problems, self.cfg, self.day)
        lines += qlines
        for a in alerts:
            self.log(f"daily: ALERT {a}")
        names = {n.name for n in self.todays()}
        stuck_entries = [
            p for p in self.problems.all(status=["open", "formalized"])
            if int(p.meta.get("formalize_tries", 0)) > 0 and not self.problems.has_statement(p)
        ]
        waiting = [p for p in self.problems.all(status=["open", "formalized"])
                   if not self.problems.has_statement(p) and not p.meta.get("unformalizable")]
        waiting.sort(key=lambda p: (-(p.tractability * p.interest), -p.found_at))
        lines += ["## List entries waiting to be stated in Lean (most promising first)", ""]
        for p in waiting:
            paper = self._paper_path(p.source) if p.source else ""
            lines += [f"- {p.ref} [{p.topic}, tractability {p.tractability}, interest "
                      f"{p.interest}, {p.origin}] {p.title} -- {p.cite()}"
                      + (f" (corpus: papers/{paper})" if paper else "")]
            rv = p.meta.get("referee") or {}
            if rv.get("comment"):
                # A question the scout raised: the Referee's note says what
                # to check before stating it.
                lines += [f"  Referee ({rv.get('score')}): {rv['comment']}"]
        # The results today's and earlier papers prove, for the stating pass:
        # each with the paper's statement and argument, so it can be stated
        # faithfully and handed to a prover with the sketch as its plan.
        lines += ["", "## Results the papers prove, waiting to be formalized (most promising first)", ""]
        for r in PaperResults(self.store).targets(limit=40):
            paper = self._paper_path(r.source) if r.source else ""
            lines += [f"### {r.ref} · {r.title}",
                      f"- [{r.topic}, tractability {r.tractability}, interest {r.interest}] "
                      f"{r.source} {r.location}" + (f" (corpus: papers/{paper})" if paper else ""),
                      "", r.statement, "", f"Proof sketch: {r.proof_sketch}", ""]
            if r.formalization:
                lines += [f"In Lean (reading note): {r.formalization}", ""]
        lines += ["", "## List entries whose main statement is not in the knowledge base", ""]
        for p in stuck_entries:
            why = "declared unformalizable: " + p.status_note if p.meta.get("unformalizable") else (
                f"{p.meta.get('formalize_tries')} attempt(s), no statement survived")
            linked = ", ".join(f"`{l['node']}` ({l['role']})" for l in p.links) or "none"
            lines += [f"### {p.ref} · {p.title}", f"- {why}", f"- source: {p.cite()}",
                      f"- linked nodes: {linked}", "", p.statement, ""]
            if p.formalization:
                lines += [f"In Lean (reading note): {p.formalization}", ""]
        rejected = {}
        for (payload,) in self.store.conn.execute(
            "SELECT payload FROM events WHERE agent='proposer' AND kind='roundtrip' AND ts >= ?",
            (self.t0,),
        ):
            d = json.loads(payload)
            if not d.get("accepted") and d.get("name") not in names:
                rejected[d.get("name")] = (d.get("issues") or []) + (d.get("lean_issues") or [])
        if rejected:
            lines += ["## Statements the round trip refused today (not in the knowledge base)", ""]
            for name, issues in rejected.items():
                lines.append(f"- `{name}`: " + " | ".join(str(i) for i in issues)[:600])
            lines.append("")
        # What is left for Claude Code's second pass: its own statements, and
        # the agents' Prover's failures (anything it attempted and did not prove).
        def card(n: Node) -> list[str]:
            out = [f"### `{n.name}` [{n.status}, {n.attempts} attempt(s)"
                   + (", parked" if n.meta.get("parked") else "")
                   + (f", thread {n.meta['thread']}" if n.meta.get("thread") else "")
                   + (f", assigned to {n.meta['assigned_prover']}" if n.meta.get("assigned_prover") else "")
                   + "]", n.informal, "", "```lean", n.statement, "```"]
            if n.last_error:
                out += ["", "Last error: " + n.last_error[:800]]
            mem = self.memory()
            tried = [a for a in mem.attempts(fingerprint=mem.node_fp(n), node_id=n.id)
                if a["kind"] in ("prove", "decompose")]
            if tried:
                out += ["", f"Recorded attempts ({len(tried)}; `aftd memory show {n.name} "
                        f"--trail` has each one's candidate and tool calls):"]
                out += [mem.attempt_line(a) for a in tried[-4:]]
            return out + [""]

        unproved = [n for n in self.store.nodes(status=["stated", "stuck"]) if n.kind == "theorem"]
        mine = [n for n in unproved if n.meta.get("assigned_prover") == "claude"]
        failed = [n for n in unproved if n.attempts > 0
                  and n.meta.get("assigned_prover") != "claude"
                  and (n.meta.get("daily") or n.updated_at >= self.t0)]
        lines += ["## Assigned to Claude Code, not yet proved", ""]
        for n in mine:
            lines += card(n)
        lines += ["## The agents' Prover tried these and failed", ""]
        for n in failed:
            lines += card(n)
        lines += ["## Today's statements not yet proved", ""]
        for n in self.todays():
            if n.kind == "theorem" and n.status not in DONE and n not in mine + failed:
                lines += [f"### `{n.name}` [{n.status}, {n.attempts} attempt(s)"
                          + (", parked" if n.meta.get("parked") else "") + "]",
                          n.informal, "", "```lean", n.statement, "```"]
                if n.last_error:
                    lines += ["", "Last error: " + n.last_error[:800]]
                lines.append("")
        lines += self.memory_section()
        lines += ["## Next in the prove queue", ""]
        for n in self.store.ready_to_prove()[:10]:
            lines.append(f"- `{n.name}` ({n.topic}, {n.attempts} attempt(s)): {n.informal[:160]}")
        out = self.cfg.log_dir / f"daily-{self.day}.md"
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text("\n".join(lines) + "\n")
        return out

    def threads_section(self) -> list[str]:
        """The research threads, in a few lines: `aftd thread today` has the rest."""
        from .kb.threads import Threads

        th = Threads(self.store, stall_sessions=self.cfg.thread_stall_sessions)
        ts = th.all(status=("active", "paused"))
        lines = ["## Research threads (`aftd thread today` gives each one's brief)", ""]
        if not ts:
            return lines + ["None open.", ""]
        for t in ts:
            last = th.last_session(t)
            lines.append(f"- {t.ref} [{t.status}] `{t.goal}`: {t.title}")
            if t.status == "paused":
                lines.append(f"    paused: {t.status_note}")
            elif last is not None and last["kind"] == "session" and last["next"]:
                lines.append(f"    next ({last['day']}): {' '.join(last['next'].split())[:300]}")
        return lines + [""]

    def memory(self):
        """The store's memory -- also in the publish phase, which runs no agents."""
        from .kb.memory import Memory

        if getattr(self, "_memory", None) is None or self._memory.store is not self.store:
            self._memory = Memory(self.cfg, self.store)
        return self._memory

    def memory_section(self) -> list[str]:
        """Today in memory: verdicts reached, repeats refused, experiments run.

        The knowledge base shows what succeeded; this is the rest of the day,
        first-hand, for whoever takes over.
        """
        mem = self.memory()
        conn = self.store.conn
        verdicts = conn.execute(
            "SELECT * FROM statement_memory WHERE updated_at >= ? AND verdict != 'settled'"
            " ORDER BY updated_at", (self.t0,)).fetchall()
        blocked = conn.execute(
            "SELECT name, failure_class, error_excerpt FROM attempts WHERE ts >= ?"
            " AND outcome='blocked' ORDER BY id", (self.t0,)).fetchall()
        experiments = mem.search_attempts(kinds=("experiment",), limit=200)
        experiments = [a for a in experiments if a["ts"] >= self.t0]
        lines = ["## Memory (everything tried today, not only what succeeded)", "",
                 "`aftd memory search <text>` searches all of it; `aftd memory show <name>` "
                 "gives one statement's full record. A statement memory refuses is refused "
                 "under any name; `aftd add --override-memory REASON` goes past it.", ""]
        if verdicts:
            lines += ["### Verdicts reached today", ""]
            for r in verdicts:
                names = ", ".join(json.loads(r["names"] or "[]")) or r["fingerprint"]
                lines.append(f"- `{names}` [{r['verdict']}]: {r['evidence'][:300]}")
            lines.append("")
        if blocked:
            lines += [f"### Repeats refused today ({len(blocked)})", ""]
            for r in blocked[:20]:
                lines.append(f"- `{r['name']}` [{r['failure_class']}]: "
                             + " ".join(r["error_excerpt"].split())[:200])
            lines.append("")
        if experiments:
            lines += ["### Experiments run today", ""]
            lines += [mem.attempt_line(a) for a in experiments[:20]]
            lines.append("")
        return lines

    # -------------------------------------------------------------- outputs
    def export_list(self) -> None:
        path = self.cfg.open_problems_md
        if path:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(self.problems.markdown())

    def news_entry(self) -> dict | None:
        def proved_label(n) -> str:
            # Someone else's result, formalized here, is not announced as ours.
            prov = (n.meta.get("provenance") if n else "") or ""
            return {"literature": "Formalized", "erratum": "Erratum"}.get(prov, "Proved")

        r = self.report
        if not (r.proved or r.formalized or r.posed_from_kb):
            return None
        by_name = {n.name: n for n in self.store.nodes()}

        def line(name: str) -> str:
            n = by_name.get(name)
            text = " ".join((n.informal if n else "").split())
            if len(text) > 260:
                text = text[:259].rsplit(" ", 1)[0] + "…"
            ref = ""
            if n and n.meta.get("open_problem_id"):
                p = self.problems.get(n.meta["open_problem_id"])
                ref = f" ({p.source})" if p and p.source else ""
            src = " ".join(str(n.meta.get("source") or "").split()) if n else ""
            if not ref and src and n.meta.get("provenance") in ("literature", "erratum"):
                ref = f" ({src if len(src) <= 140 else src[:139].rsplit(' ', 1)[0] + '…'})"
            return f"`{name}`{ref}: {text}"

        # Only arXiv sources are links: an adopted question's source is
        # "knowledgebase" and a book's is its title, and both became arxiv.org/abs/<text>
        # links until 2026-10-27, when the first made the publish fail.
        sources = []
        for ref in r.formalized:
            p = self.problems.get(ref)
            if p and p.source.startswith("arXiv:") and p.source not in sources:
                sources.append(p.source)
        # Then the day's papers: the links were only the stated entries'
        # sources, one on 2026-10-22, when sixteen papers had been read.
        sources += [f"arXiv:{aid}" for aid, _ in r.papers if f"arXiv:{aid}" not in sources]
        n_new = len([x for x in self.todays() if x.kind == "theorem"])
        # Research-level results first; the rest of what Lean accepted after them.
        links = problem_links(self.problems)
        # Only those whose blog post is approved (kb/research.py `announced`);
        # one approved since the last reading is announced now, whenever proved.
        research = [(x, announced(by_name[x], links)) for x in r.proved if x in by_name]
        research += [(n.name, announced(n, links)) for n in by_name.values()
                     if n.name not in r.proved
                     and float(n.meta.get("blog_approved") or 0) >= self.t0]
        # Each with its tier first (kb/research.py): research-level results
        # differ in weight, and the reader should see which is which.
        research = [(x, f"({tier_of(by_name[x])} tier) {why}" if tier_of(by_name[x]) else why)
                    for x, why in research if why]
        research.sort(key=lambda xw: -TIER_RANK.get(tier_of(by_name[xw[0]]), -1))
        # The rest by what it is, so a day without a research-level result
        # still says what moved: open-problem entries first, then the
        # threads, the papers' theorems, the questions posed here; the
        # helper lemmas only as a count, and a statement of ours shown false
        # as a correction, not a result.
        shown = {x for x, _ in research}
        groups: dict[str, list[str]] = {k: [] for k in (
            "problem", "thread", "formalized", "proved", "corrected", "lemma")}
        for x in r.proved:
            n = by_name.get(x)
            if x in shown or n is None:
                continue
            prov = n.meta.get("provenance") or ""
            if x.startswith("not_") and n.informal.startswith("The statement `"):
                groups["corrected"].append(x)
            elif x in links:
                groups["problem"].append(x)
            elif n.meta.get("thread"):
                groups["thread"].append(x)
            elif prov == "lemma":
                groups["lemma"].append(x)
            elif prov in ("literature", "erratum"):
                groups["formalized"].append(x)
            else:
                groups["proved"].append(x)

        def on_problem(x: str) -> str:
            ref, _title, role = links[x]
            return {"statement": f"Answers {ref}", "negation": f"Refutes {ref}"}.get(
                role, f"Partial result on {ref}")

        body = [f"Research-level. {line(x)} — {why}" for x, why in research[:12]]
        body += [f"{on_problem(x)}. {line(x)}" for x in groups["problem"][:8]]
        body += [f"Thread {by_name[x].meta['thread']}. {line(x)}" for x in groups["thread"][:6]]
        body += [f"{proved_label(by_name.get(x))}. {line(x)}" for x in groups["formalized"][:8]]
        body += [f"Proved. {line(x)}" for x in groups["proved"][:6]]
        body += [f"Corrected. {line(x)}" for x in groups["corrected"][:4]]
        body += [f"Open. {line(x)}" for x in r.open[:6]]

        n_results = results_count([by_name[x] for x, _ in research])
        if research:
            head = research_head(n_results, len(research), [why for _, why in research])
        else:
            head = "No research-level result today; the day's work is listed below."
            digest = self.digest(groups, links, by_name)
            if digest:
                head = "No research-level result today. " + digest
        paras = [head,
            f"The Proposer read {len(r.papers)} new paper(s) and listed "
            f"{len(r.problems_added) - len(r.questions_adopted)} open problem(s); "
            f"{len(r.questions_adopted)} new question(s) of AFTD's own were adopted "
            f"onto the list; {len(r.formalized)} list entries "
            f"were stated in Lean, as were {len(r.results_stated)} results the "
            f"papers prove; the Proposer posed {r.posed_from_kb} more "
            f"from what the knowledgebase already holds ({n_new} new theorem "
            f"statement(s) in all, each checked against its English in both "
            f"directions). The Prover proved {len(r.proved)} theorem(s), "
            f"{len(groups['lemma'])} of them helper lemmas, which are not listed below; "
            f"{len(r.open)} of today's statements are not yet proved and stay in "
            f"the knowledgebase, marked as such."
        ]
        paras += body
        return {
            "date": self.day,
            "kind": "daily",
            "title": f"Daily reading: {n_results} research-level, {len(r.proved)} proved, "
                     f"{len(r.open)} open",
            "research": {"results": n_results, "theorems": len(research)},
            "body": "\n\n".join(paras),
            "declarations": list(r.proved),
            "links": [
                {"label": s, "href": f"https://arxiv.org/abs/{s.removeprefix('arXiv:')}"}
                for s in sources[:12]
            ] + [{"label": "Open problems", "href": "problems/"}],
        }

    def digest(self, groups: dict[str, list[str]], links: dict, by_name: dict) -> str:
        """The day in a few checked sentences (agents/digest.py), or "": the
        material is gathered here, the model writes the prose. A failure
        costs the paragraph, never the entry."""
        if not self.cfg.daily_digest or self.over_budget():
            return ""
        r = self.report
        names: set[str] = set()
        arxiv = {aid for aid, _ in r.papers}

        def item(x: str) -> str:
            n = by_name[x]
            names.add(x)
            src = " ".join(str(n.meta.get("source") or "").split())[:200]
            arxiv.update(re.findall(r"(?<![\d.])(\d{4}\.\d{4,5})(?![\d])", src))
            return f"- `{x}`: {' '.join(n.informal.split())[:400]}" + (f" (source: {src})" if src else "")

        out = [f"## The day: {self.day}", "", "### Papers read today"]
        out += [f"- arXiv:{aid} {title}" for aid, title in r.papers[:25]] or ["- none"]
        out += ["", f"### Open-problem entries listed today: {len(r.problems_added)}"
                + (", the first 20" if len(r.problems_added) > 20 else "")]
        for ref in r.problems_added[:20]:
            p = self.problems.get(ref)
            if p is not None:
                arxiv.update(re.findall(r"\d{4}\.\d{4,5}", p.source))
                who = ("posed by the paper" if p.origin == "stated"
                       else "a question proposed here; the paper does not ask it")
                out.append(f"- {p.ref} ({who}; {p.cite()}): {p.title}")
        heads = {"problem": "Results on open-problem entries",
                 "thread": "Steps of research threads",
                 "formalized": "Published theorems formalized",
                 "proved": "Other questions proved here",
                 "corrected": "Statements of ours shown false (corrections, not results)"}
        for k, title in heads.items():
            if groups[k]:
                out += ["", f"### {title}"]
                for x in groups[k][:12]:
                    extra = ""
                    if k == "problem":
                        ref, ptitle, role = links[x]
                        extra = f" [{role} of {ref}: {ptitle}]"
                    elif k == "thread":
                        extra = f" [thread {by_name[x].meta['thread']}]"
                    out.append(item(x) + extra)
        out += ["", f"{len(groups['lemma'])} helper lemmas were proved besides; "
                f"{len(r.open)} of today's statements are still open."]
        if r.open:
            out += ["", "### Still open"] + [item(x) for x in r.open[:6] if x in by_name]
        try:
            from .agents.digest import DigestWriter
            from .llm import make_llm
            llm = getattr(getattr(self, "orch", None), "llm", None) or make_llm(
                self.cfg, log=self.log)
            return DigestWriter(self.cfg, llm, self.store, log=self.log).write(
                "\n".join(out), names, arxiv)
        except Exception as e:
            self.log(f"daily: digest failed: {type(e).__name__}: {e}")
            return ""

    def write_blog(self) -> None:
        """The research blog's drafts (agents/blog.py), after the explanations
        they draw on. They wait for Claude Code's review; without it, a draft
        that passed its checks is approved and listed in `blog_files`. A
        failure here costs the drafts, never the day."""
        from .agents import blog
        from .llm import make_llm

        self.blog_files: list[Path] = []
        if not self.cfg.research_blog:
            return
        try:
            # Share scripts/inbox_cc.sh's lock from story selection through save.
            # A slower writer can otherwise overwrite an already reviewed post.
            lock = self.root / "logs" / ".blog-draft.lock"
            lock.parent.mkdir(parents=True, exist_ok=True)
            with lock.open("a") as fh:
                try:
                    fcntl.flock(fh, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    self.log("daily: blog drafting already in progress")
                    return
                llm = getattr(getattr(self, "orch", None), "llm", None) or make_llm(
                    self.cfg, log=self.log)
                posts = blog.draft_all(self.cfg, self.store, llm, log=self.log,
                                       budget_ok=lambda: not self.over_budget())
            self.blog_files = [self.root / blog.BLOG_DIR / f"{p.slug}.json"
                               for p in posts if p.status == "approved"]
        except Exception as e:
            self.log(f"daily: blog drafts failed: {type(e).__name__}: {e}")

    def write_weekly(self) -> None:
        """On a Sunday, the report on the week it ends; on the last day of a
        month, the report on that month -- each once: a report already on file
        is not rewritten by a second run. A failure here costs the report,
        never the day's publication."""
        self.weekly_files: list[Path] = []
        today = dt.date.fromisoformat(self.day)
        if self.cfg.weekly_report and today.weekday() == 6:
            self._write_report("week", today - dt.timedelta(days=6), today)
        if self.cfg.monthly_report and (today + dt.timedelta(days=1)).day == 1:
            self._write_report("month", today.replace(day=1), today)

    def _write_report(self, period: str, start: dt.date, today: dt.date) -> None:
        from .agents import weekly
        from .llm import make_llm

        label = weekly.month_label(start) if period == "month" else weekly.week_label(start)
        name = weekly.PERIODS[period].adjective
        if weekly.report_path(self.root, label, period).is_file():
            return
        try:
            # The period's last day is over once its daily is, though before
            # midnight: the report is on the whole period, not "so far".
            over = dt.datetime.combine(today + dt.timedelta(days=1), dt.time())
            m = weekly.gather(self.store, weekly.load_news(self.root), start, period=period,
                              now=over)
            if not m.theorems:
                self.log(f"daily: {m.week}: nothing proved, no {name} report")
                return
            llm = getattr(getattr(self, "orch", None), "llm", None) or make_llm(
                self.cfg, log=self.log)
            rep = weekly.WeeklyReporter(self.cfg, llm, self.store, log=self.log).write(m)
            self.store.log("weekly", f"{name}_report", None, week=rep.week, ok=rep.ok,
                           rounds=rep.rounds, issues=rep.issues)
            if not rep.ok:
                self.log(f"daily: {name} report {m.week} failed its checks, not "
                         f"published: {'; '.join(rep.issues)}")
                return
            self.weekly_files += weekly.save(self.root, rep, today=today)
            self.log(f"daily: {name} report {m.week} written")
        except Exception as e:
            self.log(f"daily: {name} report failed: {type(e).__name__}: {e}")

    def write_news(self) -> None:
        entry = self.news_entry()
        if entry is None:
            return
        path = self.root / NEWS_PATH
        data = json.loads(path.read_text(encoding="utf-8"))
        data["entries"] = [
            e for e in data["entries"]
            if not (e.get("kind") == "daily" and e.get("date") == self.day)
        ]
        from .agents.weekly import site_words
        data["entries"].insert(0, site_words(entry))
        path.write_text(json.dumps(data, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")

    def blog_paths(self) -> list[str]:
        """The site's blog files to commit: the posts approved since the last
        publish (`aftd blog approve`), and the ones dropped since, whose file
        is gone -- an uncommitted deletion that a checkout would undo,
        putting the dropped post back on the site."""
        from .agents.blog import BLOG_DIR
        files = [str(p.relative_to(self.root))
                 for p in sorted((self.root / BLOG_DIR).glob("*.json"))]
        return files + [rel for rel in self._git("ls-files", "--", str(BLOG_DIR)).split()
                         if not (self.root / rel).exists()]

    def _git(self, *args: str, check: bool = True) -> str:
        r = subprocess.run(["git", "-C", str(self.root), *args], capture_output=True,
                           text=True)
        if check and r.returncode != 0:
            raise RuntimeError(f"git {' '.join(args)}: {r.stderr.strip()}")
        return r.stdout

    def commit_files(self) -> None:
        """Commit exactly what this run produced -- never anyone else's work.

        Other sessions share this working tree, so nothing is staged wholesale:
        the run's own Lean modules, the News file and the list export, and the
        root import file only when every module it imports is committed or in
        this commit (it is regenerated from the whole database, so it can name
        another session's module before that session has committed it).
        """
        files = []
        for n in self.made_today():
            dom = self.store.domain_of_node(n.name)
            rel = "lean/" + module_of(n.name, dom).replace(".", "/") + ".lean"
            if (self.root / rel).is_file():
                files.append(rel)
        files += [rel for rel in self.proved_pending() if rel not in files]
        for rel in (str(NEWS_PATH), str(self.cfg.open_problems_md.relative_to(self.root))
                    if self.cfg.open_problems_md else ""):
            if rel and (self.root / rel).is_file():
                files.append(rel)
        files += self.blog_paths()
        tracked = set(self._git("ls-files", "lean").split())
        root_file = "lean/AFTD.lean"
        imports = re.findall(r"^import\s+(AFTD\.[\w.']+)", (self.root / root_file).read_text(), re.M)
        missing = [m for m in imports
                   if "lean/" + m.replace(".", "/") + ".lean" not in tracked | set(files)]
        if missing:
            self.log(f"daily: not committing {root_file}: it imports uncommitted "
                     f"modules ({', '.join(missing[:5])})")
        else:
            files.append(root_file)
        msg = (f"Daily reading {self.day}: {len(self.report.proved)} proved, "
               f"{len(self.report.open)} open\n\n" + self.report.summary() + "\n")
        self._commit(files, msg)

    def proved_pending(self) -> list[str]:
        """The modules of proved nodes that git has not got as they stand:
        untracked, or rewritten since. `made_today` misses a lemma posed one
        day and proved the next, one made after the publish, and the
        sessions' (Codex, Claude Code) -- 131 modules from 21 to 30 October,
        and the root import file with them. A proved node's module is
        finished work, whoever made it, so committing it takes nothing from
        a session still at work."""
        pending = {line[3:] for line in self._git(
            "status", "--porcelain", "--untracked-files=all", "--", "lean/AFTD/Kb").splitlines()
            if line[:2] in ("??", " M", "M ", "MM")}
        if not pending:
            return []
        rows = self.store.conn.execute(
            "SELECT n.name, t.domain FROM nodes n LEFT JOIN topics t ON t.name = n.topic"
            " WHERE n.status = 'proved'")
        mods = ("lean/" + module_of(name, dom or "").replace(".", "/") + ".lean"
                for name, dom in rows)
        return sorted(rel for rel in set(mods) if rel in pending)

    def commit_reports(self) -> None:
        """Commit the week's (and month's) report and its News item, alone."""
        pages = [json.loads(p.read_text(encoding="utf-8"))
                 for p in self.weekly_files if p.relative_to(self.root) != NEWS_PATH]
        msg = ", ".join(f"{r['period']}ly report {r['week']}" for r in pages)
        self._commit([str(p.relative_to(self.root)) for p in self.weekly_files],
                     msg[0].upper() + msg[1:] + "\n")

    def _commit(self, files: list[str], msg: str) -> None:
        changed = set(self._git("status", "--porcelain", "--", *files).splitlines())
        if not changed:
            self.log("daily: nothing to commit")
            return
        if self._git("rev-parse", "--abbrev-ref", "HEAD").strip() != "master":
            self.log("daily: not on master; leaving the files uncommitted")
            return
        lock = DirLock(self.cfg.git_lock_dir, "git lock", 1800, self.log)
        if not lock.acquire():
            self.log("daily: git lock busy for 30 min; leaving the files uncommitted")
            return
        try:
            self._git("add", "--", *files)
            self._git("commit", "-q", "-m", msg, "--", *files)
            # The user also pushes from elsewhere: merge that in first.
            if gitsync.push(self.root, self.log):
                self.log(f"daily: committed and pushed {len(files)} file(s)")
            else:
                self.log(f"daily: committed {len(files)} file(s); not pushed (see above)")
        except RuntimeError as e:
            self.log(f"daily: commit/push failed: {e}")
        finally:
            lock.release()

    def publish_site(self) -> None:
        r = subprocess.run(
            [sys.executable, str(self.root / "scripts" / "publish.py"), "--push"],
            capture_output=True, text=True, cwd=self.root,
            # This run records the outcome itself (below), not publish.py.
            env={**os.environ, PUBLISH_RECORDED_ENV: "1"},
        )
        out = (r.stdout + r.stderr).strip()
        self.report.published = "ok" if r.returncode == 0 else "failed"
        self.log("daily: publish " + self.report.published + "\n" + out[-3000:])
        publish_outcome(self.cfg, self.store, self.day, r.returncode == 0, out)
