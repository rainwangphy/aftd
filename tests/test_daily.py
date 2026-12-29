"""The daily run's bookkeeping: what it formalizes, proves, reports and publishes.

The agents are stubs; the store, the list and the scheduler's queue are real.
Run with `python3 tests/test_daily.py` (no Lean, no API key, no network).
"""

from __future__ import annotations

import json
import re
import time
import shutil
import os
import sys
import tempfile
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import Config
from aftd.daily import Daily, DirLock
from aftd.kb import OpenProblems, Store

FAILS = 0
ROOT = Path(__file__).resolve().parent.parent


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + (f"   {detail}" if detail and not cond else ""))
    if not cond:
        FAILS += 1


def main() -> int:
    tmp = Path(tempfile.mkdtemp(prefix="aftd-daily-"))
    (tmp / "platform" / "web").mkdir(parents=True)
    shutil.copy(ROOT / "platform" / "web" / "news.json", tmp / "platform" / "web" / "news.json")
    cfg = Config()
    cfg.root = tmp
    cfg.db_path = tmp / "kb.sqlite3"
    cfg.open_problems_md = tmp / "export" / "open-problems.md"
    cfg.daily_formalize = 3
    cfg.log_dir = tmp / "logs"
    store = Store(cfg.db_path)
    store.upsert_topic("fair_division", "game_theory_economics", "Fair Division")
    ops = OpenProblems(store)
    good = ops.add(title="Good", statement="s " * 20, origin="stated", topic="fair_division",
                   source="arXiv:2610.00001", tractability=5, interest=4)
    vague = ops.add(title="Vague", statement="s " * 20, origin="proposed", topic="fair_division",
                    tractability=4, interest=4)
    ops.add(title="Hard", statement="s " * 20, origin="stated", topic="fair_division",
            tractability=1, interest=2)
    beyond = ops.add(title="Beyond", statement="s " * 20, origin="stated", topic="fair_division",
                     tractability=4, interest=3)
    day = "2026-10-05"

    # --------------------------------------------------------- formalize
    class StubProposer:
        def __init__(self):
            self._declined = ""
            self._escalated: dict = {}

        def formalize(self, p, **kw):
            if p.title == "Vague":
                self._declined = "the paper never defines the mechanism"
                return types.SimpleNamespace(ok=True, reason="", result=None, turns=3)
            if p.title == "Beyond":
                self._escalated = {"why": "needs a definition of the mechanism", "tried": "two drafts"}
                return types.SimpleNamespace(ok=True, reason="", result=None, turns=5)
            for name, role, deps in (("good_small_case", "partial", []),
                                     ("good_main", "statement", ["good_small_case"])):
                n = store.add_node(name=name, kind="theorem", topic=p.topic,
                                   statement=f"theorem {name} : True", status="stated",
                                   meta={"daily": kw["day"], "open_problem_id": p.id,
                                         "open_problem": role == "statement"})
                for d in deps:
                    store.add_edge(store.by_name(d).id, n.id)
                ops.link(p.id, name, role)
            return types.SimpleNamespace(ok=True, reason="", result={}, turns=9)

    proved_order: list[str] = []

    def run_prover(node):
        proved_order.append(node.name)
        store.update(node.id, status="proved", axioms="propext")
        return "proved"

    orch = types.SimpleNamespace(
        store=store, problems=ops, corpus=types.SimpleNamespace(papers=lambda: []),
        state=types.SimpleNamespace(stop=False, cost=0.0),
        _proposer=StubProposer, run_prover=run_prover,
        _claim=lambda n: True, _release=lambda n: None, llm=None,
    )
    d = Daily(cfg, log=lambda m: None, day=day)
    d.orch, d.store, d.problems, d.t0, d.seq0 = orch, store, ops, time.time(), 0
    d.proven = set()
    d.formalize()
    check("the most promising entries are formalized",
          d.report.formalized == {good.ref: ["good_small_case", "good_main"]},
          str(d.report.formalized))
    check("a declined entry is recorded and never retried",
          vague.ref in d.report.declined and ops.get(vague.id).meta.get("unformalizable")
          and vague.id not in {p.id for p in ops.formalize_targets(10)})
    from aftd.kb.inbox import Inbox
    inbox = Inbox(store)
    check("an entry the agents hand up waits in Claude Code's inbox, with why",
          (it := inbox.pending("state", beyond.ref)) is not None and "definition" in it.why
          and it.tried == "two drafts", str(inbox.items()))
    check("and a declined one too, for Claude Code to state or leave",
          inbox.pending("state", vague.ref) is not None)
    d.report.formalized.clear()
    d.formalize()
    check("the lane does not try an entry handed up again",
          ops.get(beyond.id).meta.get("formalize_tries") == 1, str(ops.get(beyond.id).meta))
    check("every attempt counts against the entry",
          ops.get(good.id).meta.get("formalize_tries") == 1)
    check("a formalized entry is no longer a target",
          good.id not in {p.id for p in ops.formalize_targets(10)})
    partial_only = ops.add(title="Partial only", statement="s " * 20, origin="stated",
                           topic="fair_division", tractability=3, interest=3)
    store.add_node(name="partial_only_case", kind="theorem", topic="fair_division",
                   statement="theorem partial_only_case : True", status="stated")
    ops.link(partial_only.id, "partial_only_case", "partial")
    check("an entry with only partial results is still a target",
          partial_only.id in {p.id for p in ops.formalize_targets(10)})
    hard = ops.add(title="Hard", statement="s " * 20, origin="stated",
                   topic="fair_division", tractability=2, interest=5)
    check("an entry rated below min_tractability is not a target",
          hard.id in {p.id for p in ops.formalize_targets(10)}
          and hard.id not in {p.id for p in ops.formalize_targets(10, min_tractability=3)})

    # ------------------------------------------------------------- prove
    old = store.add_node(name="yesterday_open", kind="theorem", topic="fair_division",
                         statement="theorem yesterday_open : True", status="stated",
                         meta={"daily": "2026-10-04"})
    parked = store.add_node(name="parked_one", kind="theorem", topic="fair_division",
                            statement="theorem parked_one : True", status="stuck",
                            meta={"daily": "2026-10-04", "parked": True})
    outside = store.add_node(name="not_daily", kind="theorem", topic="fair_division",
                             statement="theorem not_daily : True", status="stated")
    d.prove()
    check("lemmas before what needs them, today's before the rest of the queue",
          proved_order[:2] == ["good_small_case", "good_main"], str(proved_order))
    check("the Prover also picks from the rest of the ready queue",
          set(proved_order[2:]) == {"yesterday_open", "not_daily", "partial_only_case"}, str(proved_order))
    check("a parked statement is left alone", "parked_one" not in proved_order)
    check("a proved statement settles its entry",
          ops.effective_status(ops.get(good.id)) == "settled_in_lean")

    orch.state.cost = 99.0
    cfg.daily_cost_usd = 5.0
    store.add_node(name="too_late", kind="theorem", topic="fair_division",
                   statement="theorem too_late : True", status="stated", meta={"daily": day})
    d.prove()
    check("the cost cap stops the proofs", "too_late" not in proved_order
          and d.report.stopped.startswith("cost cap"))

    # ------------------------------------------------------------ report
    own = ops.add(title="Own question", statement="s " * 20, origin="proposed",
                  topic="fair_division", tractability=1, interest=5)
    d.tally()
    check("proved today counts this run's theorems",
          set(d.report.proved) == {"good_small_case", "good_main", "yesterday_open", "not_daily", "partial_only_case"},
          str(d.report.proved))
    check("today's unproved statements are reported open", d.report.open == ["too_late"])
    d.report.papers = [("2610.00001", "Good paper")]
    d.write_news()
    e = json.loads((tmp / "platform" / "web" / "news.json").read_text())["entries"][0]
    check("not called research-level before its blog post is approved",
          e["body"].startswith("No research-level result today"), e["body"][:80])
    check("an entry of AFTD's own counts as a new question, not as one a paper lists",
          d.report.questions_adopted == [own.ref]
          and f"listed {len(d.report.problems_added) - 1} open problem(s); 1 new question(s) "
              "of AFTD's own were adopted" in e["body"],
          e["body"][:400])
    gm = store.by_name("good_main")
    store.update(gm.id, meta={**gm.meta, "blog_approved": time.time()})
    d.write_news()  # a rerun replaces the day's entry
    news = json.loads((tmp / "platform" / "web" / "news.json").read_text())["entries"]
    mine = [e for e in news if e.get("kind") == "daily" and e["date"] == day]
    check("one daily entry per day", len(mine) == 1)
    e = mine[0]
    check("it lists only what was proved", set(e["declarations"]) == set(d.report.proved))
    check("it names the open ones in the text", "`too_late`" in e["body"])
    check("it links the paper", any("2610.00001" in l["href"] for l in e["links"]))
    # A formalized question of AFTD's own, or a book's entry, has no arXiv
    # page: "arxiv.org/abs/knowledge base" failed the public tests on 10-27.
    kb_q = ops.add(title="Raised here", statement="k " * 20, origin="proposed",
                   source="knowledge base", topic="fair_division", tractability=1, interest=5)
    book = ops.add(title="From a book", statement="b " * 20, origin="stated",
                   source="Winning Ways, vol. 2", topic="fair_division", tractability=1, interest=5)
    d.report.formalized.update({kb_q.ref: [], book.ref: []})
    d.write_news()
    e2 = [e for e in json.loads((tmp / "platform" / "web" / "news.json").read_text())["entries"]
          if e.get("kind") == "daily" and e["date"] == day][0]
    hrefs = [l["href"] for l in e2["links"]]
    check("only arXiv sources become arXiv links",
          all(h == "problems/" or re.fullmatch(r"https://arxiv\.org/abs/[\w./-]+", h) for h in hrefs)
          and any("2610.00001" in h for h in hrefs), str(hrefs))
    del d.report.formalized[kb_q.ref], d.report.formalized[book.ref]
    d.write_news()
    check("it leads with the research-level results: the entry settled, not its small case",
          e["body"].startswith("Research-level results today: 1. settles OP-")
          and "Research-level. `good_main`" in e["body"]
          and "Research-level. `good_small_case`" not in e["body"]
          and e["title"].startswith("Daily reading: 1 research-level, "), e["body"][:200])
    # Two research-level theorems in one blog post are one result, as the
    # status page and the paper count them.
    nd = store.by_name("not_daily")
    old_meta = dict(nd.meta)
    store.update(gm.id, meta={**store.by_name("good_main").meta, "blog": "post-a"})
    store.update(nd.id, meta={**nd.meta, "advance": "goes past the paper",
                              "blog": "post-a", "blog_approved": time.time()})
    d.write_news()
    e = [e for e in json.loads((tmp / "platform" / "web" / "news.json").read_text())["entries"]
         if e.get("kind") == "daily" and e["date"] == day][0]
    check("two theorems in one post: one research-level result, two theorems",
          e["title"].startswith("Daily reading: 1 research-level, ")
          and e["body"].startswith("Research-level results today: 1 (2 theorems). ")
          and e["research"] == {"results": 1, "theorems": 2}, e["title"] + " | " + e["body"][:120])
    store.update(nd.id, meta=old_meta)
    store.update(gm.id, meta={k: v for k, v in store.by_name("good_main").meta.items() if k != "blog"})
    d.write_news()

    # --------------------------------------------- a takeover, then publish
    store.log("daily", "daily_start", None, day=day, seq0=d.seq0, t0=d.t0)
    store.log("daily", "daily_proven", None, day=day, ids=sorted(d.proven))
    taken = store.add_node(name="claude_main_statement", kind="theorem", topic="fair_division",
                           statement="theorem claude_main_statement : True", status="stated",
                           origin="operator:claude", meta={"daily": day})
    store.update(taken.id, status="proved", axioms="propext")
    other = store.add_node(name="another_sessions_result", kind="theorem", topic="fair_division",
                           statement="theorem another_sessions_result : True", status="stated",
                           origin="operator:claude")
    store.update(other.id, status="proved", axioms="propext")
    carried = store.add_node(name="posed_yesterday_proved_today", kind="theorem",
                             topic="fair_division", status="stated", origin="proposer",
                             statement="theorem posed_yesterday_proved_today : True",
                             meta={"daily": "2026-10-04"})
    store.update(carried.id, status="proved", axioms="propext")
    later = Daily(cfg, log=lambda m: None, day=day)
    later.open_store()
    later.load_day()
    check("the publish phase finds where the day began",
          later.seq0 == d.seq0 and later.proven == d.proven)
    later.tally()
    check("a takeover's proof counts on the day",
          "claude_main_statement" in later.report.proved)
    check("a statement an earlier daily posed counts on the day it is proved",
          "posed_yesterday_proved_today" in later.report.proved)
    check("another session's result does not",
          "another_sessions_result" not in later.report.proved)
    gaps = later.write_gaps().read_text()
    check("the gap report lists what is still unproved", "`too_late`" in gaps)
    check("and the entries waiting to be stated, best first",
          "waiting to be stated" in gaps and partial_only.ref in gaps
          and good.ref not in gaps.split("waiting to be stated", 1)[1].split("##", 1)[0])

    # Claude Code's statements are not re-reviewed by the agents' model.
    reviewed = []
    orch._manager = lambda: types.SimpleNamespace(
        triage=lambda nodes, cov: reviewed.extend(n.name for n in nodes)
        or types.SimpleNamespace(ok=True, result=None))
    orch.coverage_report = lambda: ""
    store.add_node(name="agent_statement", kind="theorem", topic="fair_division",
                   statement="theorem agent_statement : True", status="stated",
                   origin="proposer", meta={"daily": day})
    store.add_node(name="claude_statement", kind="theorem", topic="fair_division",
                   statement="theorem claude_statement : True", status="stated",
                   origin="operator:claude", meta={"daily": day})
    orch.state.cost = 0.0
    d.triage()
    check("triage reviews the agents' statements, not Claude Code's",
          "agent_statement" in reviewed and "claude_statement" not in reviewed)

    # ------------------------------------------------------ batch order
    from aftd.agents.proposer import _dependency_order

    batch = [{"name": "c", "depends_on": ["b"]}, {"name": "b", "depends_on": ["a"]},
             {"name": "a"}, {"name": "x", "depends_on": ["mathlib_thing"]}]
    stubborn = store.add_node(name="never_proved", kind="theorem", topic="fair_division",
                              statement="theorem never_proved : True", status="stated")
    attempts: list[str] = []
    orch.run_prover = lambda n: attempts.append(n.name) or store.bump_attempts(n.id) and "retry"
    orch.state.cost = 0.0
    d.prove()
    check("a statement that keeps failing is tried a bounded number of times",
          0 < attempts.count("never_proved") <= cfg.prover_max_attempts, str(attempts))
    # Before the retries, memory is asked about each, in the background.
    import aftd.agents.recall as recall_mod

    asked: list[str] = []

    class StubRecall:
        def __init__(self, *a, **kw):
            pass

        def ask(self, question, node=None, **kw):
            asked.append(node.name)
            return types.SimpleNamespace(found=True, answer="#1 failed by induction", cites=[1])

    real_recall, recall_mod.MemoryRecall = recall_mod.MemoryRecall, StubRecall
    try:
        store.update(stubborn.id, status="stated", attempts=0)  # put back, counter reset
        from aftd.kb.memory import Memory as _M
        _M(cfg, store).record_attempt(kind="prove", outcome="failed", node=store.get(stubborn.id),
                                      agent="prover", approach="induction")
        t = d.prefetch_recall()
        t.join()
    finally:
        recall_mod.MemoryRecall = real_recall
    check("memory is asked about the statements the Prover will retry",
          asked == ["never_proved"], str(asked))
    check("and the answer is in that statement's prover context",
          "failed by induction" in d.memory().prefetched_recall(store.get(stubborn.id)))
    check("asked once: an answer still fresh is not asked for again", d.prefetch_recall() is None)
    store.add_node(name="kept_by_claude", kind="theorem", topic="fair_division",
                   statement="theorem kept_by_claude : True", status="stated",
                   meta={"daily": day, "assigned_prover": "claude"})
    d.prove()
    check("the agents' Prover skips what Claude Code kept", "kept_by_claude" not in attempts)
    store.update(store.by_name("kept_by_claude").id, attempts=1)
    gaps = later.write_gaps().read_text()
    kept = gaps.split("## Assigned to Claude Code, not yet proved", 1)[1].split("\n## ", 1)[0]
    failed = gaps.split("## The agents' Prover tried these and failed", 1)[1].split("\n## ", 1)[0]
    check("the second pass gets back what Claude Code kept", "`kept_by_claude`" in kept)
    check("and what the agents' Prover failed on", "`never_proved`" in failed
          and "`kept_by_claude`" not in failed)
    check("a batch is checked in dependency order",
          [i["name"] for i in _dependency_order(batch)] == ["a", "b", "c", "x"])

    # ------------------------------------------------------ manager rule
    from aftd.agents.manager import Manager

    rejected = []
    kb = types.SimpleNamespace(reject=lambda n, r, **kw: rejected.append(n.name) or True)
    mgr = Manager(cfg, cfg.manager, None, store, kb, None)
    fresh = store.add_node(name="fresh_formalization", kind="theorem", topic="fair_division",
                           statement="theorem fresh_formalization : True", status="stated",
                           meta={"open_problem": True, "open_problem_id": good.id})
    out = mgr._set_status({"name": "fresh_formalization", "status": "rejected", "reason": "x"})
    check("triage can reject a fresh formalization of a listed problem",
          not out.is_error and rejected == ["fresh_formalization"]
          and not store.get(fresh.id).meta.get("open_problem"))
    flagged = store.add_node(name="maintainer_flagged", kind="theorem", topic="fair_division",
                             statement="theorem maintainer_flagged : True", status="stated",
                             meta={"open_problem": True})
    out = mgr._set_status({"name": "maintainer_flagged", "status": "rejected", "reason": "x"})
    check("a maintainer's open problem still cannot be rejected", out.is_error)

    # ------------------------------------------------------- pose_from_kb
    posed: list[str] = []
    orch.run_proposer = lambda day, research=False: posed.append(day) or 2
    orch.state.cost = 0.0
    cfg.daily_kb_proposals, cfg.daily_kb_proposals_no_papers = 1, 3
    d.report.stopped, d.report.posed_from_kb = "", 0
    d.pose_from_kb()
    check("a day without a paper read poses more batches from the knowledge base",
          len(posed) == 3 and d.report.posed_from_kb == 6, str(posed))
    ops.record_paper("2610.00002", verdict="read", title="A paper")
    posed.clear()
    d.pose_from_kb()
    check("a day with a paper read poses the usual number", len(posed) == 1, str(posed))

    # --------------------------------------------------------- the steps
    ran: list[str] = []
    d2 = Daily(cfg, log=lambda m: None, day=day)
    d2.agents = lambda steps, lean: ran.extend(s.__name__ for s in steps) and False
    d2.run("prove")
    check("the prove step rebalances, formalizes earlier entries, then poses from the knowledge base",
          ran == ["rebalance", "formalize", "pose_from_kb", "triage", "prove", "explain"], str(ran))

    # ------------------------------------------------- the driver's day
    import argparse
    import aftd.daily
    from aftd.cli import cmd_daily

    seen = []

    class DayDaily:
        def __init__(self, cfg, **kw):
            seen.append(kw.get("day"))

        def run(self, phase):
            return types.SimpleNamespace(published="")

    args = argparse.Namespace(hours=None, cost=None, problems=None, max_papers=None,
                              no_publish=True, no_commit=True, no_scout=True,
                              no_explain=True, phase="publish")
    real, aftd.daily.Daily = aftd.daily.Daily, DayDaily
    os.environ["AFTD_DAY"] = "2026-10-11"
    try:
        cmd_daily(args, cfg)
        del os.environ["AFTD_DAY"]
        cmd_daily(args, cfg)
    finally:
        aftd.daily.Daily = real
        os.environ.pop("AFTD_DAY", None)
    check("a step past midnight keeps the day the driver fixed (AFTD_DAY)",
          seen == ["2026-10-11", None], str(seen))

    # ------------------------------------------- the passes' insert command
    from aftd.cli import build_parser
    cmd = "aftd add spec.json --daily --batch 20"
    told = [f.name for f in sorted((ROOT / "scripts").glob("daily_claude_*.md"))
            if cmd in f.read_text(encoding="utf-8")]
    args = build_parser().parse_args(cmd.split()[1:])
    check("the insert command the passes are told to run parses",
          bool(told) and args.batch == 20 and args.daily, str(told))

    # -------------------------------------------------------------- locks
    lock_path = str(tmp / "lock")
    a = DirLock(lock_path, "test", 0, lambda m: None)
    b = DirLock(lock_path, "test", 0, lambda m: None)
    check("a lock is exclusive", a.acquire() and not b.acquire())
    a.release()
    check("and released", b.acquire())

    print(f"\n{'ALL PASSED' if FAILS == 0 else f'{FAILS} FAILURE(S)'}")
    return 1 if FAILS else 0


def test_daily_and_inbox_share_blog_draft_lock(tmp_path, monkeypatch) -> None:
    import fcntl
    from aftd.agents import blog

    cfg = Config()
    cfg.root = tmp_path
    cfg.research_blog = True
    d = Daily(cfg)
    d.orch = types.SimpleNamespace(llm=object())
    d.store = object()
    lock = tmp_path / "logs" / ".blog-draft.lock"
    lock.parent.mkdir()
    calls = []

    def draft(*args, **kwargs):
        with lock.open("a") as inbox:
            try:
                fcntl.flock(inbox, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                calls.append("locked")
            else:
                calls.append("unlocked")
        return []

    monkeypatch.setattr(blog, "draft_all", draft)
    with lock.open("a") as inbox:
        fcntl.flock(inbox, fcntl.LOCK_EX | fcntl.LOCK_NB)
        d.write_blog()
    assert calls == []
    d.write_blog()
    assert calls == ["locked"]
    with lock.open("a") as inbox:
        fcntl.flock(inbox, fcntl.LOCK_EX | fcntl.LOCK_NB)


def test_blog_paths_commit_a_dropped_post() -> None:
    """A dropped post's file is deleted; the deletion is committed with the
    day, or a checkout brings the post back onto the site."""
    import subprocess

    with tempfile.TemporaryDirectory(prefix="aftd-daily-blog-") as t:
        tmp = Path(t)
        blog = tmp / "platform" / "web" / "blog"
        blog.mkdir(parents=True)
        for name in ("kept.json", "dropped.json"):
            (blog / name).write_text("{}\n")
        git = ["git", "-C", str(tmp), "-c", "user.name=t", "-c", "user.email=t@t"]
        subprocess.run(git[:3] + ["init", "-q"], check=True)
        subprocess.run(git + ["add", "."], check=True)
        subprocess.run(git + ["commit", "-qm", "posts"], check=True)
        (blog / "dropped.json").unlink()
        (blog / "new.json").write_text("{}\n")
        cfg = Config()
        cfg.root = tmp
        d = Daily(cfg, log=lambda m: None, day="2026-10-27")
        got = d.blog_paths()
        assert sorted(got) == [f"platform/web/blog/{n}.json" for n in ("dropped", "kept", "new")], got


def test_proved_pending_commits_every_proved_module() -> None:
    """A proved node's module is committed whoever made it and whenever:
    untracked or rewritten, never a statement still open."""
    import sqlite3
    import subprocess
    from types import SimpleNamespace

    with tempfile.TemporaryDirectory(prefix="aftd-daily-pending-") as t:
        tmp = Path(t)
        kb = tmp / "lean" / "AFTD" / "Kb" / "Tcs"
        kb.mkdir(parents=True)
        (kb / "OldLemma.lean").write_text("-- v1\n")
        git = ["git", "-C", str(tmp), "-c", "user.name=t", "-c", "user.email=t@t"]
        subprocess.run(git[:3] + ["init", "-q"], check=True)
        subprocess.run(git + ["add", "."], check=True)
        subprocess.run(git + ["commit", "-qm", "kb"], check=True)
        (kb / "OldLemma.lean").write_text("-- v2\n")
        for name in ("YesterdaysLemma", "OpenStatement", "Committed"):
            (kb / f"{name}.lean").write_text("--\n")
        subprocess.run(git + ["add", str(kb / "Committed.lean")], check=True)
        subprocess.run(git + ["commit", "-qm", "c"], check=True)
        conn = sqlite3.connect(":memory:")
        conn.executescript(
            "CREATE TABLE topics (name TEXT, domain TEXT);"
            "CREATE TABLE nodes (name TEXT, topic TEXT, status TEXT);"
            "INSERT INTO topics VALUES ('graphs', 'tcs');"
            "INSERT INTO nodes VALUES ('old_lemma', 'graphs', 'proved'),"
            " ('yesterdays_lemma', 'graphs', 'proved'), ('open_statement', 'graphs', 'stated'),"
            " ('committed', 'graphs', 'proved');")
        cfg = Config()
        cfg.root = tmp
        d = Daily(cfg, log=lambda m: None, day="2026-10-30")
        d.store = SimpleNamespace(conn=conn)
        got = d.proved_pending()
        assert got == [f"lean/AFTD/Kb/Tcs/{n}.lean" for n in ("OldLemma", "YesterdaysLemma")], got


def test_main():
    """So pytest runs the script too (it has no test functions of its own)."""
    assert main() == 0


if __name__ == "__main__":
    test_blog_paths_commit_a_dropped_post()
    sys.exit(main())
