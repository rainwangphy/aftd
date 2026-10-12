"""The scout and the open-problem list: feeds, checks, linking, the Proposer's side.

Run with `python3 tests/test_scout.py` (no Lean, no API key, no network).
"""

from __future__ import annotations

import datetime as dt
import sys
import tempfile
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.agents.proposer import Proposer
from aftd.agents.scout import Scout
from aftd.config import Config
from aftd.kb import AddResult, OpenProblems, PaperResults, Store
from aftd.kb.open_problems import quote_in
from aftd.llm import LLM, Reply
from aftd.orchestrator import Orchestrator
from aftd.search import Corpus
from aftd.search.feeds import (
    FeedEntry,
    category_query,
    harvest,
    oai_set,
    open_problem_passages,
    parse_feed,
    venue_query,
    venues_named,
)
from aftd.search.literature import _retry_wait

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + (f"   {detail}" if detail and not cond else ""))
    if not cond:
        FAILS += 1


class _Block(types.SimpleNamespace):
    pass


def tool_use(name: str, inp: dict, i: int = 0) -> _Block:
    return _Block(type="tool_use", id=f"tu_{name}_{i}", name=name, input=inp)


class ScriptedLLM(LLM):
    def __init__(self, script):
        self.script = list(script)

    def call(self, **kw):
        content = self.script.pop(0)
        usage = types.SimpleNamespace(input_tokens=0, output_tokens=0,
                                      cache_read_input_tokens=0,
                                      cache_creation_input_tokens=0)
        return Reply(
            message=types.SimpleNamespace(content=content),
            text="",
            tool_uses=[b for b in content if b.type == "tool_use"],
            stop_reason="tool_use",
            usage=usage,
        )


FEED = """<feed><entry>
    <id>http://arxiv.org/abs/2610.02143v2</id>
    <title>Envy  and
      Chores</title>
    <summary>We study EF1 &amp; chores.</summary>
    <category term="cs.GT" scheme="x"/><category term="econ.TH" scheme="x"/>
    <published>2026-10-01T17:46:43Z</published>
    <arxiv:comment>Full version of the EC 2026 paper</arxiv:comment>
    <author><name>A. Author</name></author><author><name>B. Author</name></author>
  </entry></feed>"""

RSS_FEED = """<feed>
  <entry><id>oai:arXiv.org:2610.03146v1</id><title>Signaling via Money</title>
    <link href="https://arxiv.org/abs/2610.03146" rel="alternate" type="text/html"/>
    <summary>arXiv:2610.03146v1 Announce Type: new
Abstract: We study money.</summary>
    <category term="econ.TH"/><published>2026-10-05T00:00:00-04:00</published>
    <arxiv:announce_type>new</arxiv:announce_type><dc:creator>C. Author</dc:creator></entry>
  <entry><title>Cross</title><link href="https://arxiv.org/abs/2610.03200v2"/>
    <summary>Abstract: x</summary><arxiv:announce_type>cross</arxiv:announce_type></entry>
  <entry><title>Old</title><link href="https://arxiv.org/abs/2501.00001"/>
    <summary>Abstract: y</summary><arxiv:announce_type>replace</arxiv:announce_type></entry>
</feed>"""

def oai_record(aid: str, cats: str, *, comment: str = "", stamp: str = "2026-10-12",
               title: str = "A paper") -> str:
    return f"""<record><header><identifier>oai:arXiv.org:{aid}</identifier>
<datestamp>{stamp}</datestamp></header><metadata>
<arXivRaw xmlns="http://arxiv.org/OAI/arXivRaw/"><id>{aid}</id>
<version version="v1"><date>Sun, 16 Aug 2026 10:41:31 GMT</date></version>
<title>{title}</title><authors>A. Author and B. Author</authors>
<categories>{cats}</categories>{f"<comments>{comment}</comments>" if comment else ""}
<abstract>We study &amp; prove.</abstract></arXivRaw></metadata></record>"""


def oai_page(records: list[str], token: str = "") -> str:
    tok = f"<resumptionToken>{token}</resumptionToken>" if token else "<resumptionToken/>"
    return ('<?xml version="1.0" encoding="UTF-8"?>'
            '<OAI-PMH xmlns="http://www.openarchives.org/OAI/2.0/"><ListRecords>'
            + "".join(records) + tok + "</ListRecords></OAI-PMH>")


OAI_EMPTY = ('<?xml version="1.0" encoding="UTF-8"?>'
             '<OAI-PMH xmlns="http://www.openarchives.org/OAI/2.0/">'
             '<error code="noRecordsMatch">No records</error></OAI-PMH>')


PAPER = (
    "Introduction. We prove that EF1 allocations exist for two agents.\n"
    + "Filler text. " * 200
    + "\nConclusion. We conjecture that an EF1 and PO allocation of chores exists "
    "for every instance with three agents and bivalued costs, but our technique "
    "does not extend.\n"
    + "More filler. " * 200
)


def main() -> int:
    tmp = Path(tempfile.mkdtemp(prefix="aftd-scout-"))

    # ------------------------------------------------------------ feeds
    [e] = parse_feed(FEED)
    check("the version is stripped from the id", e.arxiv_id == "2610.02143")
    check("title whitespace is collapsed", e.title == "Envy and Chores")
    check("entities are decoded", e.abstract == "We study EF1 & chores.")
    check("categories, date, comment, authors are read",
          e.categories == ("cs.GT", "econ.TH") and e.published == "2026-10-01"
          and "EC 2026" in e.comment and e.authors == "A. Author, B. Author")
    d0, d1 = dt.date(2026, 10, 1), dt.date(2026, 10, 3)
    check("category query is a dated OR",
          category_query(["cs.GT", "econ.TH"], d0, d1)
          == "(cat:cs.GT OR cat:econ.TH) AND submittedDate:[202610010000 TO 202610032359]")
    check("venue query searches the comment with the year",
          venue_query(["EC", "Economics and Computation"], [2026, 2027], d0, d1).startswith(
              '(co:"EC" OR co:"Economics and Computation") AND (co:2026 OR co:2027) AND '))
    urls: list[str] = []

    def fake_get(url: str) -> str:
        urls.append(url)
        if "oaipmh.arxiv.org" in url:
            raise RuntimeError("HTTP 503")
        if "rss.arxiv.org" in url:
            return RSS_FEED
        if "cat%3A" in url:
            raise RuntimeError("HTTP 429")
        return FEED

    got = harvest(categories=["cs.GT", "econ.TH"],
                  venues={"EC": ["EC", "Economics and Computation"], "SODA": ["SODA"]},
                  since=d0, until=d1, get=fake_get, pause=0)
    check("a failed OAI-PMH harvest falls back to the search API",
          "oaipmh.arxiv.org" in urls[0] and "export.arxiv.org" in urls[1], str(urls))
    check("all venues go out as one query, after the category one",
          sum("export.arxiv.org" in u for u in urls) == 2, str(urls))
    check("a refused category query falls back to the RSS announcement",
          any(u == "https://rss.arxiv.org/atom/cs.GT+econ.TH" for u in urls))
    by = {e.arxiv_id: e for e in got}
    check("RSS keeps new and cross-listed papers, not replacements",
          set(by) == {"2610.02143", "2610.03146", "2610.03200"}, str(sorted(by)))
    check("the RSS abstract loses its announce prefix",
          by["2610.03146"].abstract == "We study money." and by["2610.03146"].authors == "C. Author")
    check("a venue paper is credited to the venue its comment names",
          by["2610.02143"].via == ["venue:EC"], str(by["2610.02143"].via))
    check("archive groups are OAI sets; other archives sit under physics",
          [oai_set(c) for c in ("cs.GT", "econ.TH", "math.CO", "quant-ph")]
          == ["cs", "econ", "math", "physics:quant-ph"])
    pages = {
        "set=cs": oai_page([oai_record("2610.12477", "cs.GT econ.TH", comment="EC 2026"),
                            oai_record("2011.08174", "cs.GT", title="Revised old paper")],
                           token="tok1"),
        "resumptionToken=tok1": oai_page([
            oai_record("2610.20001", "cs.LG", comment="to appear at SODA 2027"),
            oai_record("2610.20002", "cs.LG", comment="SODA 2019 version"),
            oai_record("2610.20003", "cs.LG")]),
        "set=econ": OAI_EMPTY,
    }
    urls.clear()

    def oai_get(url: str) -> str:
        urls.append(url)
        return next(v for k, v in pages.items() if k in url)

    got = harvest(categories=["cs.GT", "cs.DS", "econ.TH"],
                  venues={"EC": ["EC"], "SODA": ["SODA"]},
                  since=dt.date(2026, 10, 9), until=dt.date(2026, 10, 12),
                  get=oai_get, pause=0)
    by = {e.arxiv_id: e for e in got}
    check("OAI-PMH: one harvest per archive group, pages followed, nothing else asked",
          len(urls) == 3 and all("oaipmh.arxiv.org" in u for u in urls)
          and "from=2026-10-09" in urls[0] and "until=2026-10-12" in urls[0], str(urls))
    check("a new paper in the categories is kept, though submitted months before",
          "2610.12477" in by and by["2610.12477"].via == ["arxiv:cs.GT,cs.DS,econ.TH", "venue:EC"],
          str(by.get("2610.12477")))
    check("its fields are read from arXivRaw",
          by["2610.12477"].abstract == "We study & prove."
          and by["2610.12477"].categories == ("cs.GT", "econ.TH")
          and by["2610.12477"].published == "2026-10-12")
    check("an old paper revised in the window is not new", "2011.08174" not in by)
    check("a paper outside the categories comes in through the venue its comment names",
          by.get("2610.20001") is not None and by["2610.20001"].via == ["venue:SODA"])
    check("a venue named with another year, or none, does not",
          "2610.20002" not in by and "2610.20003" not in by, str(sorted(by)))
    check("authors read as the API lists them",
          by["2610.12477"].authors == "A. Author, B. Author", by["2610.12477"].authors)
    urls.clear()

    def busy(url: str) -> str:
        urls.append(url)
        return "<html><body>busy</body></html>" if "oaipmh" in url else FEED

    harvest(categories=["cs.GT"], venues={}, since=dt.date(2026, 10, 9),
            until=dt.date(2026, 10, 12), pause=0, get=busy)
    check("a page that is not OAI-PMH is a failure, not an empty day",
          any("export.arxiv.org" in u for u in urls), str(urls))
    check("venue names match whole words only",
          venues_named("to appear at SODA 2027", {"EC": ["EC"], "SODA": ["SODA"]}) == ["SODA"])
    check("Retry-After is honoured, else the wait doubles, within the cap",
          _retry_wait("12", 3, 30, 300) == 12 and _retry_wait(None, 2, 30, 300) == 120
          and _retry_wait(None, 9, 30, 300) == 300)
    passages = open_problem_passages(PAPER, window=80)
    check("the conjecture passage is extracted",
          "we conjecture that an ef1 and po" in passages.lower())
    check("filler far from any cue is not", passages.count("Filler text.") < 20)
    sectioned = ("intro " * 3000 + "\n### 5 Open problems\nWe ask whether X holds.\n"
                 + "tail " * 3000 + " a conjecture of Y " + "end " * 3000)
    out = open_problem_passages(sectioned, limit=600, window=50)
    check("an open-problems section comes first and survives the budget",
          "We ask whether X holds." in out and "conjecture of Y" not in out)

    corpus = Corpus(tmp / "corpus")
    corpus.add_text("first paper", slug="one")
    corpus.search("first")  # caches the file listing
    corpus.add_text("second paper about Toffoli", slug="two")
    check("a paper added mid-run is searchable", "Toffoli" in corpus.search("Toffoli"))

    # ------------------------------------------------------------ quotes
    check("a quote survives reflowed whitespace and punctuation",
          quote_in("We conjecture that an EF1 and PO allocation of chores exists, for every instance",
                   PAPER.replace(" ", "  ")))
    check("a paraphrase does not",
          not quote_in("We believe EF1 and PO allocations of chores always exist", PAPER))
    check("a short quote is refused", not quote_in("we conjecture that", PAPER))

    # ------------------------------------------------------------ the list
    store = Store(tmp / "kb.sqlite3")
    store.upsert_topic("fair_division", "game_theory_economics", "Fair Division")
    ops = OpenProblems(store)
    p = ops.add(title="EF1+PO for bivalued chores, n=3", statement="x " * 20,
                origin="stated", source="arXiv:1", location="Conj 1", topic="fair_division")
    check("ids read as OP-n", ops.get("OP-1").id == p.id and ops.get("op-1") is not None)
    check("a duplicate title is caught",
          ops.duplicate_of(title="EF1+PO for Bivalued Chores n=3", source="", location="") is not None)
    check("same source and location is caught",
          ops.duplicate_of(title="other", source="arXiv:1", location="conj. 1") is not None)
    check("a fresh entry is open", ops.effective_status(p) == "open")
    store.add_node(name="partial_case", kind="theorem", topic="fair_division",
                   statement="theorem partial_case : True", status="proved")
    ops.link(p.id, "partial_case", "partial")
    check("a proved partial result only makes it formalized",
          ops.effective_status(ops.get(p.id)) == "formalized")
    store.add_node(name="main_case", kind="theorem", topic="fair_division",
                   statement="theorem main_case : True", status="stated")
    ops.link(p.id, "main_case", "statement")
    check("an unproved statement node: formalized", ops.effective_status(ops.get(p.id)) == "formalized")
    store.update(store.by_name("main_case").id, status="proved")
    check("a proved statement node settles it in Lean",
          ops.effective_status(ops.get(p.id)) == "settled_in_lean")
    check("the export says so", "## Settled in Lean (1)" in ops.markdown())

    # ------------------------------------------------------------ scout run
    cfg = Config()
    cfg.db_path = tmp / "kb.sqlite3"
    cfg.papers_dir = tmp / "papers"
    cfg.open_problems_md = tmp / "open-problems.md"
    cfg.scout_avoid = [r"\bOEIS\b"]
    entries = [
        FeedEntry("2610.00001", "Chores and EF1", "A", "We study chores.", "2026-10-01",
                  ("cs.GT",), via=["arxiv:cs.GT"]),
        FeedEntry("2610.00002", "A deep learning benchmark", "B", "Benchmarks.", "2026-10-01",
                  ("cs.GT",), via=["arxiv:cs.GT"]),
        FeedEntry("2610.00003", "New OEIS conjectures", "C", "Sequences.", "2026-10-01",
                  ("cs.DM",), via=["arxiv:cs.DM"]),
    ]
    fetched = types.SimpleNamespace(arxiv_id="2610.00001", title="Chores and EF1", authors="A",
                                    abstract="We study chores.", body=PAPER, text=PAPER)
    good = {
        "title": "EF1 and PO for three agents with bivalued chores",
        "origin": "stated",
        "statement": "For every chore instance with three agents whose costs take two "
                     "values, does an allocation exist that is both EF1 and Pareto optimal?",
        "location": "Conclusion",
        "topic": "fair_division",
        "tractability": 3, "interest": 4,
        "formalization": "Finset allocations; small cases by decide",
    }
    result = {
        "title": "EF1 allocations of goods exist for two agents",
        "statement": "For every instance with two agents and additive valuations over a "
                     "finite set of goods there is an allocation that is envy-free up to one good.",
        "location": "Theorem 1",
        "proof_sketch": "Run the cut-and-choose procedure on the goods ordered by the first "
                        "agent's value, let the second agent choose, and check EF1 for the "
                        "first agent by removing the most valuable good from the other bundle.",
        "topic": "fair_division", "tractability": 4, "interest": 5,
        "formalization": "Finset allocations, additive valuations as functions to rationals",
    }
    script = [
        # screening: keep the chores paper only
        [tool_use("submit_screening", {"keep": [
            {"arxiv_id": "2610.00001v1", "topic": "fair_division", "priority": 4,
             "reason": "conjecture on chores"}]})],
        # reading, round 1: a paraphrased quote and a proposal with no rationale
        [tool_use("submit_open_problems", {"problems": [
            {**good, "quote": "We believe EF1 and PO allocations of chores always exist"},
            {**good, "title": "Four agents", "origin": "proposed", "location": "after Thm 1"},
        ], "results": [{**result, "quote": "We show that two agents always have EF1 allocations"}]})],
        # round 2: fixed
        [tool_use("submit_open_problems", {"problems": [
            {**good, "quote": "We conjecture that an EF1 and PO allocation of chores "
                              "exists for every instance with three agents"},
            {**good, "title": "Four agents", "origin": "proposed", "location": "after Thm 1",
             "statement": "For every chore instance with four agents whose costs take two "
                          "values, does an EF1 and Pareto optimal allocation exist?",
             "rationale": "The paper settles two agents and conjectures three; its "
                          "argument is specific to three and nothing in it rules out "
                          "four, which is the next case."},
        ], "results": [{**result, "quote": "We prove that EF1 allocations exist for two agents"}]})],
    ]
    from aftd.agents.referee import Review

    class StubReferee:
        def __init__(self, score):
            self.n, self.calls = score, []

        def score(self, *, topic, candidates, context):
            self.calls.append([c["name"] for c in candidates])
            return [Review(name=c["name"], scores=dict.fromkeys(
                        ("significance", "novelty", "depth", "tractability"), self.n),
                        axis_ok=False, comment="n up to 4 settles it")
                    for c in candidates]

    store2 = Store(cfg.db_path)
    harsh = StubReferee(2)
    scout = Scout(cfg, store2, ScriptedLLM(script), corpus=Corpus(cfg.papers_dir),
                  log=lambda m: None, fetch=lambda aid, **kw: fetched,
                  feed=lambda **kw: list(entries), referee=harsh)
    summary = scout.run(since=d0, until=d1)
    ops2 = OpenProblems(store2)
    papers = {r["arxiv_id"]: r for r in ops2.papers()}
    check("an avoided paper is skipped", papers.get("2610.00003", {}).get("verdict") == "skipped")
    check("a dropped abstract is screened out",
          papers.get("2610.00002", {}).get("verdict") == "screened_out")
    check("the kept paper is read", papers.get("2610.00001", {}).get("verdict") == "read")
    added = [p for p in ops2.all() if p.found_by == "scout"]
    check("both entries are added after the fix", len(added) == 2, str([p.title for p in added]))
    check("the stated one keeps its quote and source",
          any(p.origin == "stated" and p.quote and p.source == "arXiv:2610.00001" for p in added))
    check("the summary counts them", summary["added"] == 2 and summary["read"] == 1)
    raised = next(p for p in added if p.origin == "proposed")
    stated = next(p for p in added if p.origin == "stated")
    check("only the problem the scout raised itself goes to the referee",
          harsh.calls == [[raised.ref]], str(harsh.calls))
    raised, stated = ops2.get(raised.id), ops2.get(stated.id)
    check("one it scores below the bar is dropped, with its review as the reason",
          raised.status == "dropped" and "n up to 4 settles it" in raised.status_note
          and raised.meta.get("referee", {}).get("score") == 2.0, f"{raised.status} {raised.status_note}")
    check("a stated problem is untouched", stated.status == "open" and "referee" not in stated.meta)
    ops2.set_status(raised.id, "open")  # the Proposer's checks below use it as an open entry
    kept = ops2.add(title="Five agents", statement="For five agents " + "x " * 20, origin="proposed",
                    source="arXiv:2610.00001", location="after Thm 2", topic="fair_division",
                    rationale="the next case")
    scout.referee = StubReferee(4)
    scout.referee_raised([kept.id])
    kept = ops2.get(kept.id)
    check("one it scores well stays open, its review kept for the stating pass",
          kept.status == "open" and kept.meta["referee"]["score"] == 4.0
          and "axis_ok" not in kept.meta["referee"], str(kept.meta))
    prs = PaperResults(store2)
    [rec] = prs.all() or [None]
    check("a proven result is recorded once its quote is the paper's",
          rec is not None and rec.source == "arXiv:2610.00001" and rec.location == "Theorem 1"
          and rec.proof_sketch.startswith("Run the cut-and-choose"), str(prs.all()))
    check("the summary counts results", summary["results"] == 1)
    check("results are not open problems",
          all(p.title != result["title"] for p in ops2.all()))
    check("the full text went into the corpus",
          any(p.source == "arXiv:2610.00001" and p.path.startswith("scout/") for p in Corpus(cfg.papers_dir).papers()))
    check("the list is exported", "EF1 and PO for three agents" in cfg.open_problems_md.read_text())
    again = Scout(cfg, store2, ScriptedLLM([]), corpus=Corpus(cfg.papers_dir),
                  log=lambda m: None, feed=lambda **kw: list(entries))
    check("a paper is never read twice", again.candidates(since=d0, until=d1) == [])

    # ------------------------------------------------------------ proposer side
    target = next(p for p in added if p.origin == "stated")
    inserted = []

    def add_declaration(**kw):
        n = store2.add_node(name=kw["name"], kind=kw["kind"], topic=kw["topic"],
                            statement=kw["statement"], status="stated", meta=kw["meta"])
        inserted.append(n)
        return AddResult(True, node=n)

    cfg.roundtrip = False
    kb = types.SimpleNamespace(add_declaration=add_declaration, env=None)
    prop = Proposer(cfg, cfg.proposer, None, store2, kb, None, corpus=Corpus(cfg.papers_dir),
                    problems=ops2)
    prop._topic = "fair_division"
    stmt = {"name": "chores_ef1_po_three_bivalued", "kind": "theorem", "informal": "...",
            "provenance": "literature", "source": "arXiv:2610.00001",
            "statement": "theorem chores_ef1_po_three_bivalued : True",
            "difficulty": "research", "interest": 4}
    out = prop._submit({"statements": [{**stmt, "open_problem": "OP-999"}]})
    check("a link to a missing entry is refused", not inserted and "not on the list" in out.content)
    out = prop._submit({"statements": [{**stmt, "open_problem": target.ref}]})
    node = store2.by_name("chores_ef1_po_three_bivalued")
    check("a statement node is flagged open and linked",
          node is not None and node.meta.get("open_problem") is True
          and node.meta.get("open_problem_id") == target.id)
    check("the entry now counts as formalized",
          ops2.effective_status(ops2.get(target.id)) == "formalized")
    view = types.SimpleNamespace(problems=ops2, cfg=cfg)
    shown = Orchestrator.open_problems_for(view, "fair_division")
    check("the Proposer is shown only entries still open",
          "Four agents" in shown and target.title not in shown)
    # Formalizing: a call does not end while the main statement is missing.
    other = next(p for p in added if p.origin == "proposed")
    prop._formalizing = other
    out = prop._submit({"statements": [
        {**stmt, "name": "four_agents_small_case", "open_problem": other.ref,
         "open_problem_role": "partial"},
        {**stmt, "name": "four_agents_main", "open_problem": "OP-999"},
    ]})
    check("a formalizing call goes on while the main statement is missing",
          not out.done and "not in the knowledge base yet" in out.content)
    out = prop._submit({"statements": [
        {**stmt, "name": "four_agents_main", "open_problem": other.ref}]})
    check("and ends once it is in", out.done)
    prop._formalizing = None
    ops2.set_status(target.id, "dropped", "test")
    out = prop._submit({"statements": [{**stmt, "name": "again_one", "open_problem": target.ref}]})
    check("a dropped entry is no longer a target", "not a target" in out.content)

    print(f"\n{'ALL PASSED' if FAILS == 0 else f'{FAILS} FAILURE(S)'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
