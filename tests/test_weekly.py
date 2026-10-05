"""The interpreter's weekly report. No Lean and no API key needed."""

from __future__ import annotations

import datetime as dt
import json
import sys
import tempfile
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.agents import weekly
from aftd.config import Config
from aftd.kb import OpenProblems, Store

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label
          + (f"   {detail}" if detail and not cond else ""))
    if not cond:
        FAILS += 1


class ScriptedLLM:
    """Answers each call from a queue of report submissions."""

    def __init__(self, answers):
        self.answers = list(answers)
        self.calls: list[list[dict]] = []

    def call(self, *, spec, system, messages, tools=None, agent="?", **kw):
        self.calls.append([dict(m) for m in messages])
        block = types.SimpleNamespace(type="tool_use", id=f"t{len(self.calls)}",
                                      name="submit_weekly_report", input=self.answers.pop(0))
        msg = types.SimpleNamespace(content=[block], stop_reason="tool_use", usage=None)
        return types.SimpleNamespace(message=msg, text="", tool_uses=[block],
                                     stop_reason="tool_use", usage=None)


MONDAY = dt.date(2026, 9, 28)


def at(day: dt.date, hour: int = 12) -> float:
    return dt.datetime.combine(day, dt.time(hour)).timestamp()


def main() -> int:
    tmp = Path(tempfile.mkdtemp(prefix="aftd-weekly-"))
    cfg = Config()
    cfg.db_path = tmp / "kb.sqlite3"
    cfg.root = tmp
    store = Store(cfg.db_path)
    OpenProblems(store)  # its tables, scouted_papers among them

    def node(name, *, when, status="proved", axioms="propext", event=True, **kw):
        n = store.add_node(name=name, kind=kw.pop("kind", "theorem"), topic="fair_division",
                           statement=f"theorem {name} : True", proof=":= trivial",
                           status=status, **kw)
        store.conn.execute("UPDATE nodes SET created_at=?, axioms=? WHERE id=?",
                           (when, axioms, n.id))
        if event and status == "proved":
            store.log("kb", "node_proved", n.id, name=name)
            store.conn.execute("UPDATE events SET ts=? WHERE id=(SELECT MAX(id) FROM events)",
                               (when,))
        store.conn.commit()
        return n

    wed = MONDAY + dt.timedelta(days=2)
    node("efx_counterexample", when=at(wed), informal="EFX fails for 3 agents.",
         meta={"source": "arXiv:2609.10493"})
    node("efx_helper_bound", when=at(wed), informal="A bound.",
         meta={"source": "arXiv:2609.10493"})
    node("old_result", when=at(MONDAY - dt.timedelta(days=3)), informal="Last week.")
    node("next_week", when=at(MONDAY + dt.timedelta(days=8)), informal="Too late.")
    node("uses_sorry", when=at(wed), axioms="sorryAx", informal="Not verified.")
    node("no_event", when=at(MONDAY + dt.timedelta(days=6), 23), event=False,
         informal="Inserted proved on Sunday night.")
    node("still_open", when=at(wed), status="stated", informal="An open conjecture.")
    node("a_def", when=at(wed), kind="def", informal="A definition.")
    # Re-verified this week, first proved before it: not this week's news.
    reproved = node("reproved", when=at(MONDAY - dt.timedelta(days=10)), informal="Old.")
    store.log("kb", "node_proved", reproved.id, name="reproved")
    store.conn.execute("INSERT INTO scouted_papers (arxiv_id, title, authors, verdict, "
                       "scanned_at) VALUES (?,?,?,?,?)",
                       ("2609.10493", "Chores and EFX", "Ada Lovelace, Alan Turing", "read",
                        at(MONDAY)))
    store.conn.commit()

    news = [
        {"date": "2026-10-01", "kind": "proof", "title": "EFX fails",
         "body": "From arXiv:2609.10493.", "declarations": ["efx_counterexample"]},
        {"date": "2026-10-02", "kind": "proof", "title": "An earlier result announced",
         "body": "b", "declarations": ["old_result"]},
        {"date": "2026-10-05", "kind": "proof", "title": "Next week's", "body": "b",
         "declarations": ["next_week"]},
        {"date": "2026-10-03", "kind": "daily", "title": "Daily reading", "body": "b"},
    ]

    print("1. weeks")
    check("a label is the ISO week", weekly.week_label(MONDAY) == "2026-W40")
    check("2026-W40 is the week of 28 Sep", weekly.parse_week("2026-W40") == MONDAY)
    check("a date names its week", weekly.parse_week("2026-10-04") == MONDAY)
    check("by default, the week that contains yesterday: on Monday, the week just ended",
          weekly.parse_week(None, dt.date(2026, 10, 5)) == MONDAY)
    check("midweek, the current week",
          weekly.parse_week(None, dt.date(2026, 10, 1)) == MONDAY)
    try:
        weekly.parse_week("last week")
        check("nonsense is refused", False)
    except ValueError:
        check("nonsense is refused", True)

    print("2. the material is assembled by code")
    m = weekly.gather(store, news, MONDAY, now=dt.datetime(2026, 10, 5, 11))
    names = m.names()
    check("this week's verified theorems are in",
          {"efx_counterexample", "efx_helper_bound", "no_event"} <= names, str(names))
    check("an announced theorem counts as the week's even if proved earlier",
          "old_result" in names)
    check("other weeks are out", "next_week" not in names)
    check("a re-verification is not a new result", "reproved" not in names)
    check("untrusted axioms are out", "uses_sorry" not in names)
    check("definitions and open statements are not theorems proved",
          "a_def" not in names and "still_open" not in names)
    check("only the week's announcements", [a["title"] for a in m.announcements]
          == ["EFX fails", "An earlier result announced"])
    check("open statements are kept by their English", m.open == ["An open conjecture."])
    check("sources and titles", m.titles.get("2609.10493") == "Chores and EFX"
          and m.theorems[0].source == "arXiv:2609.10493")
    check("authors are known, to be kept out", "Ada Lovelace" in m.authors)
    check("a finished week is not partial", not m.partial)
    st = m.stats()
    check("numbers are computed", st["theorems"] == 4 and st["sources"] == 1
          and st["open"] == 1 and st["papers_read"] == 1, str(st))
    prompt = weekly.render_material(m, "English")
    check("the prompt groups by paper", "#### arXiv:2609.10493 — Chores and EFX" in prompt)
    check("open statements are not named in the prompt",
          "still_open" not in prompt and "An open conjecture." in prompt)

    print("3. the mechanical check")
    good = {
        "title": "EFX fails for three agents",
        "lede": "A counterexample from arXiv:2609.10493 settles the question.",
        "sections": [
            {"heading": "EFX fails", "body": "The question was open.\n\nNow `efx_counterexample` "
             "settles it.", "declarations": ["efx_counterexample", "efx_helper_bound"]},
            {"heading": "An earlier result", "body": "Announced this week.",
             "declarations": ["old_result"]},
        ],
        "outlook": "Whether four agents behave the same is open.",
    }

    def issues(**over):
        rep = weekly.WeeklyReport(week=m.week, start="2026-09-28", end="2026-10-04")
        a = {**good, **over}
        rep.title, rep.lede, rep.outlook = a["title"], a["lede"], a["outlook"]
        rep.sections = a["sections"]
        return weekly.check_report(rep, m)

    check("a grounded report passes", issues() == [], str(issues()))
    bad = issues(sections=[{**good["sections"][0], "declarations": ["still_open"]},
                           good["sections"][1]])
    check("an open statement listed as reported is caught",
          any("still_open" in x for x in bad), str(bad))
    bad = issues(lede="By `still_open`, it holds.")
    check("an open statement named in backticks is caught",
          any("still_open" in x for x in bad), str(bad))
    bad = issues(lede="See arXiv:2501.00001.")
    check("an invented arXiv number is caught", any("2501.00001" in x for x in bad), str(bad))
    bad = issues(sections=[good["sections"][0]])
    check("an uncovered announcement is caught",
          any("An earlier result announced" in x for x in bad), str(bad))
    bad = issues(lede="Ada Lovelace asked this.")
    check("a researcher's name is caught", any("Ada Lovelace" in x for x in bad), str(bad))
    bad = issues(lede="Smith et al. asked this.")
    check('"et al." is caught', any("et al" in x for x in bad), str(bad))
    bad = issues(sections=[{**good["sections"][0], "declarations": []}, good["sections"][1]])
    check("a section must name what it reports", any("names no theorem" in x for x in bad))
    bad = issues(sections=[{**good["sections"][0], "body": "**Bold** claim."},
                           good["sections"][1]])
    check("Markdown in a body is caught", any("plain text" in x for x in bad))
    many = " ".join(f"`{x}`" for x in sorted(names))
    weekly.MAX_NAMED_IN_BODY = len(names) - 1
    bad = issues(sections=[{**good["sections"][0], "body": many}, good["sections"][1]])
    weekly.MAX_NAMED_IN_BODY = 4
    check("prose that names every lemma is caught", any("in its prose" in x for x in bad),
          str(bad))

    print("4. refused, fixed, accepted")
    cfg.interpreter_max_rounds = 2
    first = {**good, "lede": "By `still_open` and arXiv:2501.00001."}
    llm = ScriptedLLM([first, good])
    rep = weekly.WeeklyReporter(cfg, llm, store, log=lambda *_: None).write(m)
    check("accepted on the second submission", rep.ok and rep.rounds == 2, str(rep.issues))
    feedback = json.dumps(llm.calls[1][-1]["content"], default=str)
    check("the refusal names what to fix", "still_open" in feedback and "2501.00001" in feedback)
    check("the computed numbers are kept", rep.stats == m.stats())
    md = rep.to_markdown()
    check("Markdown has the sections, the numbers and the disclaimer",
          "## EFX fails" in md and "Lean accepted 4 new theorems" in md
          and "1 statement posed this week is not yet proved" in md
          and "not itself machine-checked" in md)

    llm = ScriptedLLM([first, first])
    flagged = weekly.WeeklyReporter(cfg, llm, store, log=lambda *_: None).write(m)
    check("out of rounds: kept, flagged", not flagged.ok and flagged.issues)

    print("5. publishing")
    (tmp / weekly.NEWS_PATH).parent.mkdir(parents=True, exist_ok=True)
    (tmp / weekly.NEWS_PATH).write_text(json.dumps({"about": "x", "entries": news}))
    try:
        weekly.save(tmp, flagged)
        check("a flagged report is never published", False)
    except ValueError:
        check("a flagged report is never published", True)
    today = dt.date(2026, 10, 5)
    written = weekly.save(tmp, rep, today=today)
    weekly.save(tmp, rep, today=today)  # again: replaces, never duplicates
    page = json.loads(weekly.report_path(tmp, "2026-W40").read_text())
    check("the report is stored where the site reads it",
          written[0] == tmp / "platform/web/weekly/2026-W40.json"
          and page["title"] == good["title"])
    check("the site's sentences are stored with it",
          page["numbers"].startswith("Lean accepted 4") and "Lean" in page["disclaimer"])
    entries = json.loads((tmp / weekly.NEWS_PATH).read_text())["entries"]
    ws = [e for e in entries if e["kind"] == "weekly"]
    check("one News item per week, first, dated the Monday after",
          len(ws) == 1 and entries[0] is not None and entries[0]["kind"] == "weekly"
          and ws[0]["date"] == "2026-10-05", str(ws))
    check("it links the report's page", ws[0]["links"][0]["href"] == "weekly/2026-W40/")

    print("6. the daily run writes it on Mondays, once")
    from aftd.daily import Daily

    calls = []
    real = weekly.WeeklyReporter.write
    weekly.WeeklyReporter.write = lambda self, mm: (calls.append(mm.week), rep)[1]
    try:
        cfg.weekly_weekday = 0
        weekly.report_path(tmp, "2026-W40").unlink()
        for day in ("2026-10-06", "2026-10-05", "2026-10-05"):
            d = Daily(cfg, log=lambda *_: None, day=day)
            d.store = store
            d.orch = types.SimpleNamespace(llm=ScriptedLLM([]))
            d.write_weekly()
        check("written on Monday for the week just ended, and only once",
              calls == ["2026-W40"], str(calls))
        cfg.weekly_weekday = -1
        weekly.report_path(tmp, "2026-W40").unlink()
        d = Daily(cfg, log=lambda *_: None, day="2026-10-05")
        d.store = store
        d.write_weekly()
        check("weekly_weekday = -1 turns it off", calls == ["2026-W40"])
    finally:
        weekly.WeeklyReporter.write = real

    print(f"\n{'ALL PASSED' if not FAILS else str(FAILS) + ' FAILED'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
