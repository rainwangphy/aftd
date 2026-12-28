"""The interpreter's weekly report. No Lean and no API key needed."""

from __future__ import annotations

import datetime as dt
import json
import sys
import tempfile
import types
from dataclasses import replace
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
                                      name=tools[0]["name"], input=self.answers.pop(0))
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
    cfg.weekly_review = False  # section 4 turns it on, with a scripted reviewer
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
         meta={"source": "arXiv:2609.10493 Thm 7", "provenance": "erratum",
               "blog_approved": 1.0, "tier": "medium"})
    node("efx_helper_bound", when=at(wed), informal="A bound.",
         meta={"source": "arXiv:2609.10493", "provenance": "lemma"})
    node("old_result", when=at(MONDAY - dt.timedelta(days=3)), informal="Last week.",
         meta={"provenance": "original"})
    node("other_paper", when=at(wed), informal="From elsewhere.",
         meta={"source": "arXiv:2601.00001 Prop. 3.1", "provenance": "literature"})
    node("next_week", when=at(MONDAY + dt.timedelta(days=8)), informal="Too late.")
    node("uses_sorry", when=at(wed), axioms="sorryAx", informal="Not verified.")
    node("imported_lemma", when=at(wed), informal="From a Lean library.",
         meta={"provenance": "literature",
               "lean_from": {"repo": "https://example.org/lib", "file": "Lib/A.lean"}})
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
    store.conn.execute("INSERT INTO topics (name, domain, title) VALUES (?,?,?)",
                       ("fair_division", "gt", "Fair Division"))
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
          {"efx_counterexample", "efx_helper_bound", "no_event", "other_paper"} <= names,
          str(names))
    check("an announced theorem counts as the week's even if proved earlier",
          "old_result" in names)
    check("other weeks are out", "next_week" not in names)
    check("a re-verification is not a new result", "reproved" not in names)
    check("untrusted axioms are out", "uses_sorry" not in names)
    check("declarations imported from a Lean library are out", "imported_lemma" not in names)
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
    check("provenance is counted", (st["erratum"], st["lemma"], st["original"],
                                     st["literature"]) == (1, 1, 1, 1), str(st))
    check("the prompt carries each theorem's provenance and citation",
          "efx_counterexample [erratum; source: arXiv:2609.10493 Thm 7; research-level, medium tier]"
          in weekly.render_material(m, "English"))
    check("numbers are computed", st["theorems"] == 5 and st["sources"] == 2
          and st["open"] == 1 and st["papers_read"] == 1, str(st))
    prompt = weekly.render_material(m, "English")
    check("every arXiv id the writer is shown may be cited",
          weekly._arxiv(prompt) <= m.arxiv_ids(), str(weekly._arxiv(prompt) - m.arxiv_ids()))
    check("an erratum is research-level, and the prompt lists it first",
          st["research"] == 1 and "- efx_counterexample (medium tier): shows a published claim false "
          "(arXiv:2609.10493 Thm 7)" in prompt, str(st))
    check("the prompt groups by paper, with its field",
          "#### arXiv:2609.10493 — Chores and EFX (2 theorem(s); field: Fair Division)" in prompt)
    check("the fields are the topics' titles", m.fields() == ["Fair Division"])
    check("open statements are not named in the prompt",
          "still_open" not in prompt and "An open conjecture." in prompt)

    print("3. the mechanical check")
    efx = {
        "headline": "Envy-free allocations up to any item can fail for three agents",
        "outcome": "disproved",
        "plain": "Splitting chores fairly among three people is sometimes impossible.",
        "before": "Every chore instance with three agents was conjectured to admit an EFX allocation.",
        "answer": "No: an explicit instance has none.",
        "why": "It corrects the conjecture of arXiv:2609.10493.",
        "idea": "", "source": "2609.10493", "main": "efx_counterexample",
        "declarations": ["efx_helper_bound"], "highlight": True,
    }
    old = {"headline": "An earlier result", "outcome": "proved", "plain": "It was true.",
           "before": "It was open.",
           "answer": "Yes.", "why": "It closes the question.", "main": "old_result",
           "declarations": ["old_result"], "highlight": False}
    good = {
        "title": "Fair chore splitting fails for three agents",
        "summary": "A counterexample settles the question for three agents.",
        "lead": {"main": "efx_counterexample", "title": "Three people, no fair split",
                 "story": "Three people share chores.\n\n  Sometimes   no split is fair.",
                 "example": {"caption": "The instance.", "header": ["Chore", "Cost"],
                             "rows": [["a", "1"], ["b", "2"]]}},
        "fields": [{"name": "Fair Division", "context": "One conjecture falls.",
                    "results": [efx, old]}],
        "outlook": ["Whether four agents behave the same is open."],
        "glossary": [{"term": "EFX", "meaning": "envy-free up to any item"}],
    }

    def submit(a: dict):
        r = weekly.WeeklyReporter(cfg, None, store, log=lambda *_: None)
        r._m = m
        r._rep = weekly.WeeklyReport(week=m.week, start="2026-09-28", end="2026-10-04")
        r._submit(a)
        return r._rep

    def issues(**over):
        return submit({**good, **over}).issues

    def card(**kw):
        return [{**good["fields"][0], "results": [{**efx, **kw}, old]}]

    rep0 = submit(good)
    check("a grounded report passes", rep0.issues == [], str(rep0.issues))
    check("the research-level result's card says why, the others' do not",
          [r["research"] for r in rep0.results()]
          == ["shows a published claim false (arXiv:2609.10493 Thm 7)", ""])
    check("the Markdown has a section for it",
          "## Research-level results\n\n- **Envy-free allocations up to any item can fail "
          "for three agents.** shows a published claim false" in rep0.to_markdown())
    no_card = issues(lead={**good["lead"], "main": "old_result"},
                     fields=[{**good["fields"][0], "results": [{**old, "highlight": True}]}])
    check("a research-level result without a card of its own is refused",
          any("efx_counterexample is a research-level result" in x for x in no_card), str(no_card))
    check("the story keeps its paragraphs, each tidied",
          rep0.lead["story"] == "Three people share chores.\n\nSometimes no split is fair."
          and rep0.lead["example"]["rows"] == [["a", "1"], ["b", "2"]], str(rep0.lead))
    bad = issues(title="EFX fails", summary="The EFX question is settled.",
                 fields=card(plain="EFX can fail."))
    check("the title, the summary and plain lines take no abbreviations",
          sum("reader outside the field" in x for x in bad) == 3, str(bad))
    bad = issues(lead={**good["lead"], "story": "The EFX question."})
    check("nor does the story", any("the story (story)" in x and "EFX" in x for x in bad),
          str(bad))
    bad = issues(lead={**good["lead"], "main": "old_result"})
    check("the story tells a highlight", any("highlighted result" in x for x in bad), str(bad))
    bad = issues(lead={**good["lead"], "main": "nope"})
    check("the story names one of the results", any("not the main theorem" in x for x in bad))
    bad = issues(lead={})
    check("the story is required", any("story of the week is missing" in x for x in bad))
    bad = issues(lead={**good["lead"], "example": {"caption": "x", "header": ["A", "B"],
                                                    "rows": [["1"]]}})
    check("a ragged example table is caught", any("one cell per column" in x for x in bad))
    bad = issues(lead={**good["lead"], "example": {**good["lead"]["example"],
                                                    "rows": [["a", "4096"]]}})
    check("an example's numbers are grounded like any other", any("4096" in x for x in bad))
    check("a story without an example is fine",
          issues(lead={k: v for k, v in good["lead"].items() if k != "example"}) == [])
    check("the short version is the minute, the plain highlights and the story",
          rep0.short_minutes() == 1 and "Splitting chores fairly among three people is "
          "sometimes impossible." in rep0.short() and "It was true." not in rep0.short())
    r0 = rep0.results()[0]
    check("main joins the declarations; a bare arXiv number is normalised",
          r0["declarations"] == ["efx_counterexample", "efx_helper_bound"]
          and r0["source"] == "arXiv:2609.10493", str(r0))
    bad = issues(fields=card(declarations=["still_open"]))
    check("an open statement listed as a result's theorem is caught",
          any("still_open" in x for x in bad), str(bad))
    bad = issues(summary="By `efx_counterexample`, it holds.")
    check("no backticks in the prose", any("backticks" in x for x in bad), str(bad))
    bad = issues(summary="See arXiv:2501.00001.")
    check("an invented arXiv number is caught", any("2501.00001" in x for x in bad), str(bad))
    bad = issues(fields=card(source="arXiv:2501.00002"))
    check("an invented source is caught", any("2501.00002" in x for x in bad), str(bad))
    bad = issues(fields=[{**good["fields"][0], "results": [efx]}])
    check("an uncovered announcement is caught",
          any("An earlier result announced" in x for x in bad), str(bad))
    m.period = "month"
    bad = issues(fields=[{**good["fields"][0], "results": [efx]}])
    check("a month need not cover every announcement: its weeks did",
          not any("An earlier result announced" in x for x in bad), str(bad))
    check("a month does not want every research-level result a card of its own",
          not any("give it a result of its own" in x for x in bad), str(bad))
    m.period = "week"
    import dataclasses
    saved = list(m.theorems)
    efx_t = next(t for t in m.theorems if t.name == "efx_counterexample")
    m.theorems = [dataclasses.replace(t, post="2026-10-01-op-1") if t is efx_t else t
                  for t in m.theorems]
    m.theorems.append(dataclasses.replace(m.theorems[[t.name for t in m.theorems].index(
        "efx_counterexample")], name="efx_sibling"))
    bad = issues()
    check("a blog post's theorems are one research-level result: one of them as main covers it",
          not any("give it a result of its own" in x for x in bad), str(bad))
    check("the prompt lists a post's theorems on one line",
          "- efx_counterexample, efx_sibling (medium tier)" in weekly.render_material(m, "English"))
    m.theorems = saved + [dataclasses.replace(efx_t, name=f"r{i}", post=f"p{i}")
                          for i in range(weekly.PERIODS["week"].max_results + 1)]
    bad = issues()
    check("a week with more research-level results than results does not ask for each one",
          not any("give it a result of its own" in x for x in bad)
          and any("should" in x for x in bad), str(bad))
    m.theorems = saved
    check("a month is short: fewer results and words than a week",
          weekly.PERIODS["month"].max_results < weekly.PERIODS["week"].max_results
          and weekly.PERIODS["month"].max_words < weekly.PERIODS["week"].max_words)
    bad = issues(summary="Ada Lovelace asked this.")
    check("a researcher's name is caught", any("Ada Lovelace" in x for x in bad), str(bad))
    bad = issues(summary="Smith et al. asked this.")
    check('"et al." is caught', any("et al" in x for x in bad), str(bad))
    store.conn.execute("UPDATE nodes SET informal=? WHERE name='other_paper'",
                       ("From elsewhere: QBFJR is stronger.",))
    store.conn.commit()
    m2 = weekly.gather(store, news, MONDAY, now=dt.datetime(2026, 10, 5, 11))
    rep2 = weekly.WeeklyReport(week=m2.week, start="2026-09-28", end="2026-10-04")
    rep2.title, rep2.summary = good["title"], "Quick bounded free justified representation fails."
    rep2.fields = submit(good).fields
    bad = weekly.check_report(rep2, m2)
    check("a guessed expansion of a paper's abbreviation in the prose is caught",
          any("'Quick bounded free justified representation' for QBFJR" in x for x in bad),
          str(bad))
    store.conn.execute("UPDATE nodes SET informal=? WHERE name='other_paper'",
                       ("From elsewhere: the TCS bound holds.",))
    store.conn.commit()
    m3 = weekly.gather(store, news, MONDAY, now=dt.datetime(2026, 10, 5, 11))
    rep2.summary = "It answers to coordinated switches."
    bad = weekly.check_report(rep2, m3)
    check("three words whose initials spell a three-letter abbreviation by chance pass",
          not any("for TCS" in x for x in bad), str(bad))
    rep2.summary = "The TCS (tight coordinated stability) bound fails."
    bad = weekly.check_report(rep2, m3)
    check("a three-letter abbreviation guessed beside the abbreviation is caught",
          any("'tight coordinated stability' for TCS" in x for x in bad), str(bad))
    bad = issues(summary="A major result, and the first mechanism of its kind.")
    check("hype and priority claims are caught",
          any("'major'" in x and "'the first mechanism'" in x for x in bad), str(bad))
    check("'the first agent' is not a priority claim",
          issues(fields=card(answer="No: the first agent envies.")) == [])
    bad = issues(fields=card(answer="**No.**"))
    check("Markdown in the prose is caught", any("plain text" in x for x in bad))
    bad = issues(fields=card(answer="The XYZ and QA questions are settled."))
    check("an abbreviation the glossary does not define is caught",
          any("glossary" in x and "XYZ" in x and "QA" in x for x in bad), str(bad))
    check("one the glossary defines, even inside a compound, passes",
          issues(fields=card(answer="The Droop-EFX question is settled.")) == [])
    g = submit({**good, "fields": card(answer="MMS, PJR+ and PROPm are settled."),
                "glossary": good["glossary"] + [
                    {"term": "MMS", "meaning": "Something invented."},
                    {"term": "QQ", "meaning": "Unused, so dropped."}]}).glossary
    terms = {x["term"]: x["meaning"] for x in g}
    check("standard terms need no definition, and get the curated one",
          terms.get("MMS") == weekly.TERMS["MMS"] and "PROPm" in terms, str(terms))
    check("a standard term brings the terms its definition uses",
          "PJR" in terms and "PJR+" in terms, str(sorted(terms)))
    check("a term the prose never uses is dropped; the model's own are kept",
          "QQ" not in terms and terms.get("EFX") == weekly.TERMS["EFX"], str(sorted(terms)))
    bad = issues(summary="Theorem 4.1 of the paper fails.")
    check("an invented reference is caught", any("Theorem 4.1" in x for x in bad), str(bad))
    bad = issues(fields=card(answer="No: the ratio is 7/9, and 12 agents suffice."))
    check("invented numbers are caught", any("7/9" in x and "12" in x for x in bad), str(bad))
    bad = issues(summary="Twenty-one questions were settled.")
    check("a spelled-out count is a number too", any("twenty-one" in x for x in bad), str(bad))
    check("small integers are not numbers to ground",
          issues(fields=card(answer="No: with 3 agents.")) == [])
    bad = issues(fields=card(why="It corrects a 2015 conjecture."))
    check("an invented year is caught", any("2015" in x for x in bad), str(bad))
    gl = good["glossary"] + [{"term": "XYZ", "meaning": "Extra yield zone: invented."}]
    xyz = card(answer="The XYZ question.")
    bad = issues(fields=xyz, glossary=gl)
    check("a guessed expansion of a paper's own term is caught",
          any("never expands" in x for x in bad), str(bad))
    gl = good["glossary"] + [{"term": "XYZ", "meaning": "XYZ: the paper's own notion."}]
    check("starting with the term itself is fine",
          issues(fields=xyz, glossary=gl) == [], str(issues(fields=xyz, glossary=gl)))
    gl = good["glossary"] + [{"term": "XYZ", "meaning": "a notion."}]
    bad = issues(fields=xyz, glossary=gl)
    check("a definition without its expansion is caught",
          any("what it stands for" in x for x in bad), str(bad))
    bad = issues(fields=card(answer=" ".join(["word"] * 60)))
    check("a card past its word limit is caught",
          any("answer has 60 words" in x for x in bad), str(bad))
    keep = weekly.PERIODS["week"]
    weekly.PERIODS["week"] = replace(keep, max_words=20)
    bad = issues()
    weekly.PERIODS["week"] = keep
    check("a report past the ten-minute length is caught",
          any("ten-minute" in x for x in bad), str(bad))
    bad = issues(fields=[{**good["fields"][0], "name": "Algebra"}])
    check("a field that is not one of the week's is caught", any("Algebra" in x for x in bad))
    lit = {**old, "headline": "A published result, checked", "main": "other_paper",
           "declarations": ["other_paper"], "source": "arXiv:2601.00001"}
    with_lit = lambda **kw: [{**good["fields"][0], "results": [efx, old, {**lit, **kw}]}]
    bad = issues(fields=with_lit())
    check("a formalization may not be called proved",
          any("labelled literature" in x and "must be formalized" in x for x in bad), str(bad))
    check("called formalized, it passes",
          issues(fields=with_lit(outcome="formalized")) == [],
          str(issues(fields=with_lit(outcome="formalized"))))
    bad = issues(fields=with_lit(outcome="formalized", highlight=True))
    check("a formalization is never a highlight", any("not a highlight" in x for x in bad))
    bad = issues(fields=card(outcome="proved"))
    check("an erratum must be called disproved", any("must be disproved" in x for x in bad))
    bad = issues(fields=card(main="efx_helper_bound"))
    check("a helper lemma is not a result's main theorem",
          any("helper lemma" in x for x in bad), str(bad))
    main = good["fields"][0]["results"][0]["main"]
    bad = issues(fields=card(main="efx_helper_bound", declarations=["efx_helper_bound", main]))
    check("the refusal names the theorem among its declarations to use instead",
          any("helper lemma" in x and f"among its declarations: {main}" in x for x in bad),
          str(bad))
    check("a reference the citation abbreviates is grounded (Thm 7 = Theorem 7)",
          issues(fields=card(why="It refutes Theorem 7 of arXiv:2609.10493.")) == [],
          str(issues(fields=card(why="It refutes Theorem 7 of arXiv:2609.10493."))))
    bad = issues(fields=card(declarations=["efx_helper_bound", "other_paper"]))
    check("a result that mixes two papers is caught",
          any("mixes papers" in x for x in bad), str(bad))
    bad = issues(fields=card(outcome="maybe"))
    check("an unknown outcome is caught", any("outcome must be" in x for x in bad))
    bad = issues(fields=card(highlight=False))
    check("there must be a highlight", any("highlights" in x for x in bad), str(bad))
    check("reading time is computed from the words",
          rep0.minutes() == 1 and rep0.words() > 50, str(rep0.words()))

    print("4. refused, fixed, reviewed, accepted")
    cfg.weekly_max_rounds = 2
    cfg.weekly_review = False
    first = {**good, "summary": "By `still_open`, the XYZ question, arXiv:2501.00001."}
    cfg.weekly_chinese = False  # section 4b turns it on
    llm = ScriptedLLM([first, good])
    rep = weekly.WeeklyReporter(cfg, llm, store, log=lambda *_: None).write(m)
    check("accepted on the second submission", rep.ok and rep.rounds == 2, str(rep.issues))
    feedback = json.dumps(llm.calls[1][-1]["content"], default=str)
    check("the refusal names everything to fix", all(
        x in feedback for x in ("backticks", "XYZ", "2501.00001")), feedback[:400])
    check("the computed numbers are kept", rep.stats == m.stats())
    md = rep.to_markdown()
    check("Markdown: one minute, at a glance, cards, terms, numbers, disclaimer",
          all(x in md for x in ("## The week in one minute", "## At a glance",
                                "| Fair Division | Envy-free", "**Before.**",
                                "## The story of the week: Three people", "| a | 1 |",
                                "## Terms", "Lean accepted 5 new theorems",
                                "1 statement posed this week is not yet proved",
                                "This report covers 2 results in 1 field.",
                                "Of these, 1 is new here, 1 corrects a published claim, "
                                "1 formalizes a published result and 1 is a helper lemma.",
                                "not itself machine-checked", "min read")), md[:300])

    llm = ScriptedLLM([first, first])
    flagged = weekly.WeeklyReporter(cfg, llm, store, log=lambda *_: None).write(m)
    check("out of rounds: kept, flagged", not flagged.ok and flagged.issues)

    cfg.weekly_review = True
    cfg.weekly_max_rounds = 3
    wrong = {"problems": [
        {"result": 1, "field": "outcome", "problem": "the source calls it settled the other way",
         "quote": "From arXiv:2609.10493."},
        {"result": 2, "field": "answer", "problem": "invented, and unquotable",
         "quote": "a sentence that is nowhere in the material"},
    ]}
    llm = ScriptedLLM([good, wrong, good, {"problems": []}])
    rev = weekly.WeeklyReporter(cfg, llm, store, log=lambda *_: None).write(m)
    check("a passing report is reviewed; a quoted problem sends it back",
          rev.ok and rev.rounds == 2 and len(llm.calls) == 4, str(rev.issues))
    back = json.dumps(llm.calls[2][-1]["content"], default=str)
    check("the writer is told the problem with its quote",
          "settled the other way" in back and "From arXiv:2609.10493." in back, back[:300])
    check("a problem the reviewer cannot quote is dropped", "unquotable" not in back)
    review_prompt = json.dumps(llm.calls[1][0]["content"], default=str)
    check("the reviewer sees every card and the material",
          "Result 1. [disproved]" in review_prompt and "Chores and EFX" in review_prompt)

    class CutOff:
        """Every reply cut off at max_tokens, before any tool call."""
        def call(self, **kw):
            msg = types.SimpleNamespace(content=[], stop_reason="max_tokens", usage=None)
            return types.SimpleNamespace(message=msg, text="", tool_uses=[],
                                         stop_reason="max_tokens", usage=None)
    unfinished = weekly.WeeklyReviewer(cfg, CutOff(), store, log=lambda *_: None).review(rev, m)
    check("a review cut off before it reports is not a pass",
          any("did not finish" in x for x in unfinished), str(unfinished))
    cfg.weekly_review = False

    print("4b. the Chinese version")
    zh = {
        "title": "三人分家务：公平分配可能不存在",
        "summary": "一个反例回答了三人情形的问题。",
        "lead": {"title": "三个人，没有公平的分法", "story": "三个人分家务。\n\n有时没有公平的分法。",
                 "caption": "这个实例。", "header": ["家务", "成本"],
                 "rows": [["a", "1"], ["b", "2"]]},
        "results": [{"n": 1, "headline": "三人家务的 EFX 分配可能不存在", "plain": "三个人分家务，有时怎么分都不公平。"},
                    {"n": 2, "headline": "一个较早的结果", "plain": "它成立。"}],
        "outlook": ["四个人是否也一样，仍未解决。"],
        "glossary": [{"term": "EFX", "meaning": "任意一件物品意义下的无嫉妒。"}],
    }
    cfg.weekly_chinese = True
    zh_labelled = {**zh, "results": [{**zh["results"][0], "headline": "【否定】" + zh["results"][0]["headline"]},
                                     zh["results"][1]]}
    llm = ScriptedLLM([good, {**zh, "summary": "Ada Lovelace 证明了 12 个猜想，这是突破。",
                              "results": zh["results"][:1]}, zh_labelled])
    zrep = weekly.WeeklyReporter(cfg, llm, store, log=lambda *_: None).write(m)
    back = json.dumps(llm.calls[2][-1]["content"], default=str, ensure_ascii=False)
    check("an accepted report is translated; a bad translation is sent back with every reason",
          zrep.ok and zrep.zh and len(llm.calls) == 3
          and all(x in back for x in ("Ada Lovelace", "12", "突破", "numbered 1 to 2")), back[:400])
    check("the translation is kept per result, in order, with the terms it uses",
          [r["headline"] for r in zrep.zh["results"]] == ["三人家务的 EFX 分配可能不存在", "一个较早的结果"]
          and zrep.zh["glossary"][0]["meaning"] == "任意一件物品意义下的无嫉妒。"
          and "n" not in zrep.zh["results"][0], str(zrep.zh)[:300])
    bad = weekly.check_zh({**zh, "lead": {**zh["lead"], "rows": [["a", "1"], ["b", "3"]]},
                           "results": zh["results"], "outlook": zh["outlook"],
                           "glossary": []}, zrep, m)
    check("the example's numbers must survive translation", any("cell for cell" in x for x in bad),
          str(bad))
    bad = weekly.check_zh({**zh, "title": "Fair division fails", "results": [
        {**zh["results"][0], "plain": "三个人的 QQX 不存在。"}, zh["results"][1]]}, zrep, m)
    check("untranslated text and undefined abbreviations are caught",
          any("not in Chinese" in x for x in bad) and any("QQX" in x for x in bad), str(bad))
    bad = weekly.check_zh({**zh, "glossary": [{"term": "XYZ", "meaning": "极简约束：一个概念。"}]},
                          zrep, m)
    check("a paper's own term is not given a guessed expansion in Chinese",
          any("never guess" in x for x in bad), str(bad))
    check("numbers inside Chinese text are read", weekly._zh_numbers("有13,824个，比例3/2") ==
          {"13824", "3/2"})
    llm = ScriptedLLM([good] + [{**zh, "summary": "Smith 等人证明了。"}] * 5)
    cfg.weekly_max_rounds = 2
    zfail = weekly.WeeklyReporter(cfg, llm, store, log=lambda *_: None).write(m)
    check("a translation that keeps failing is left out; the English report stands",
          zfail.ok and not zfail.zh and any("等人" in x or "names" in x for x in zfail.zh_issues),
          str(zfail.zh_issues))
    md = zrep.to_markdown()
    check("the Markdown carries the Chinese version",
          "中文版" in md and "**否定** 三人家务" in md and "本文由模型" in md, md[-400:])
    cfg.weekly_max_rounds = 3
    cfg.weekly_chinese = False
    rep = zrep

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
          and page["title"] == good["title"] and page["format"] == weekly.FORMAT)
    check("what the site prints is stored with it",
          page["numbers"].startswith("Lean accepted 5") and "Lean" in page["disclaimer"]
          and page["minutes"] == rep.minutes() and page["outcomes"]["disproved"] == "Disproved")
    check("the short version's time and the Chinese version are stored with it",
          page["short_minutes"] == 1 and page["zh"]["title"] == zh["title"]
          and page["zh_outcomes"]["disproved"] == "否定" and "Lean" in page["zh_disclaimer"])
    entries = json.loads((tmp / weekly.NEWS_PATH).read_text())["entries"]
    ws = [e for e in entries if e["kind"] == "weekly"]
    check("one News item per week, first, dated the Monday after",
          len(ws) == 1 and entries[0]["kind"] == "weekly"
          and ws[0]["date"] == "2026-10-05", str(ws))
    check("the News item carries the highlights and links the page",
          "Disproved. Envy-free" in ws[0]["body"]
          and ws[0]["links"][0]["href"] == "weekly/2026-W40/")

    print("6. the daily run writes it after Sunday's daily, once")
    from aftd.daily import Daily

    calls = []
    real = weekly.WeeklyReporter.write
    weekly.WeeklyReporter.write = lambda self, mm: (calls.append((mm.week, mm.partial)), rep)[1]
    try:
        cfg.weekly_report = True
        cfg.monthly_report = False
        weekly.report_path(tmp, "2026-W40").unlink()
        for day in ("2026-10-03", "2026-10-04", "2026-10-04", "2026-10-05"):
            d = Daily(cfg, log=lambda *_: None, day=day)
            d.store = store
            d.orch = types.SimpleNamespace(llm=ScriptedLLM([]))
            d.write_weekly()
        check("written on Sunday for the week it ends, and only once",
              [w for w, _ in calls] == ["2026-W40"], str(calls))
        check("on the whole week, not the week so far", calls[0][1] is False, str(calls))

        weekly.report_path(tmp, "2026-W40").unlink()
        steps = []
        d = Daily(cfg, log=lambda *_: None, day="2026-10-04")
        d.store = store
        d.orch = types.SimpleNamespace(llm=ScriptedLLM([]))
        d.publish_day = lambda: steps.append("publish")
        d.commit_reports = lambda: steps.append("commit")
        d.publish_site = lambda: steps.append("site")
        d.run("publish")
        check("the day's publication writes no report",
              steps == ["publish"] and not weekly.report_path(tmp, "2026-W40").is_file(),
              str(steps))
        d.run("weekly")
        check("its own step writes it, commits it alone and updates the site",
              steps == ["publish", "commit", "site"]
              and weekly.report_path(tmp, "2026-W40").is_file(), str(steps))
        d.run("weekly")
        check("run again, it commits and publishes nothing",
              steps == ["publish", "commit", "site"], str(steps))

        cfg.weekly_report = False
        weekly.report_path(tmp, "2026-W40").unlink()
        d = Daily(cfg, log=lambda *_: None, day="2026-10-04")
        d.store = store
        d.write_weekly()
        check("weekly_report = False turns it off", len(calls) == 2, str(calls))
    finally:
        weekly.WeeklyReporter.write = real

    print("7. months")
    SEP = dt.date(2026, 9, 1)
    check("a month is labelled YYYY-MM", weekly.month_label(SEP) == "2026-09")
    check("2026-09 is September", weekly.parse_month("2026-09") == SEP)
    check("a date names its month", weekly.parse_month("2026-09-30") == SEP)
    check("by default, the month that contains yesterday: on the 1st, the month just ended",
          weekly.parse_month(None, dt.date(2026, 10, 1)) == SEP)
    check("months end on their last day", weekly.month_end(dt.date(2028, 2, 1)) == dt.date(2028, 2, 29))
    for bad in ("2026-13", "September"):
        try:
            weekly.parse_month(bad)
            check(f"{bad!r} is refused", False)
        except ValueError:
            check(f"{bad!r} is refused", True)
    mm = weekly.gather(store, news, SEP, now=dt.datetime(2026, 10, 1, 11), period="month")
    got = mm.names()
    check("the month's window is the calendar month",
          (mm.week, mm.start, mm.end, mm.period, mm.partial)
          == ("2026-09", SEP, dt.date(2026, 9, 30), "month", False), str((mm.week, mm.end)))
    check("September's theorems are in, October's are out",
          {"efx_counterexample", "efx_helper_bound", "other_paper", "old_result"} <= got
          and "next_week" not in got and "no_event" not in got, str(got))
    mprompt = weekly.render_material(mm, "English")
    check("the prompt asks for the monthly report, in the month's words",
          mprompt.startswith("Write the monthly report for 2026-09 (September 2026)")
          and "read month" in mprompt and "### The month's numbers" in mprompt
          and "this week" not in mprompt)
    mrep = weekly.WeeklyReport.from_json({**rep.to_json(), "week": "2026-09",
                                          "start": "2026-09-01", "end": "2026-09-30",
                                          "period": "month", "stats": mm.stats()})
    check("a month spans its name", mrep.span() == "September 2026")
    check("its numbers speak of the month", "this month" in mrep.numbers()
          and "this week" not in mrep.numbers())
    mwritten = weekly.save(tmp, mrep, today=dt.date(2026, 10, 1))
    mpage = json.loads(weekly.report_path(tmp, "2026-09", "month").read_text())
    check("a monthly report is stored apart from the weekly ones",
          mwritten[0] == tmp / "platform/web/monthly/2026-09.json" and mpage["period"] == "month")
    entries = json.loads((tmp / weekly.NEWS_PATH).read_text())["entries"]
    ms = [e for e in entries if e["kind"] == "monthly"]
    check("its News item is a monthly one, linking its page, and the weekly one stays",
          len(ms) == 1 and ms[0]["month"] == "2026-09" and ms[0]["date"] == "2026-10-01"
          and ms[0]["title"].startswith("September 2026: ")
          and ms[0]["links"][0]["href"] == "monthly/2026-09/"
          and any(e["kind"] == "weekly" for e in entries), str(ms))
    weekly.save(tmp, mrep, today=dt.date(2026, 10, 1))
    entries = json.loads((tmp / weekly.NEWS_PATH).read_text())["entries"]
    check("saving again replaces it", sum(e["kind"] == "monthly" for e in entries) == 1)

    calls = []
    real = weekly.WeeklyReporter.write
    weekly.WeeklyReporter.write = lambda self, m_: (calls.append((m_.period, m_.week)), mrep)[1]
    try:
        cfg.weekly_report = False
        cfg.monthly_report = True
        weekly.report_path(tmp, "2026-09", "month").unlink()
        for day in ("2026-09-29", "2026-09-30", "2026-09-30", "2026-10-01"):
            d = Daily(cfg, log=lambda *_: None, day=day)
            d.store = store
            d.orch = types.SimpleNamespace(llm=ScriptedLLM([]))
            d.write_weekly()
        check("written on the month's last day, after its daily, and only once",
              calls == [("month", "2026-09")], str(calls))
        cfg.monthly_report = False
        weekly.report_path(tmp, "2026-09", "month").unlink()
        d = Daily(cfg, log=lambda *_: None, day="2026-09-30")
        d.store = store
        d.write_weekly()
        check("monthly_report = False turns it off", calls == [("month", "2026-09")])
    finally:
        weekly.WeeklyReporter.write = real

    print(f"\n{'ALL PASSED' if not FAILS else str(FAILS) + ' FAILED'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
