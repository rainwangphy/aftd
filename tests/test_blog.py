"""The research blog: stories, the writer's checks, drafts, approval. No Lean
and no API key needed."""

from __future__ import annotations

import json
from dataclasses import replace
import sys
import tempfile
import datetime as dt
import time
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.agents import blog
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
    """Answers each call from a queue of submissions."""

    def __init__(self, answers):
        self.answers = list(answers)

    def call(self, *, spec, system, messages, tools=None, agent="?", **kw):
        block = types.SimpleNamespace(type="tool_use", id=f"t{len(self.answers)}",
                                      name=tools[0]["name"], input=self.answers.pop(0))
        msg = types.SimpleNamespace(content=[block], stop_reason="tool_use", usage=None)
        return types.SimpleNamespace(message=msg, text="", tool_uses=[block],
                                     stop_reason="tool_use", usage=None)


GOOD = {
    "title": "Every instance with three agents has an answer",
    "abstract": "The question of arXiv:2609.10493 is answered, and checked in Lean.",
    "introduction": "The question comes from arXiv:2609.10493.",
    "preliminaries": "Definition 1. An answer is $x = 3$.",
    "result": "The main theorem `op_one_answer` says so.",
    "proof": "It follows from `helper_one`.",
    "discussion": "Larger instances stay open.",
    "main": "op_one_answer",
}


def test_hexagon_references():
    citations = ("Hexagon 2612.04045v1, hexagon:2612.04045 and "
                 "https://hexagonmath.org/pdf/2612.04045v1")
    node = types.SimpleNamespace(informal=citations, meta={"source": "https://hexagonmath.org/2612.04045v1"})
    story = blog.Story(key="OP-1", day="2026-12-19", theorems=[node], notes={})
    assert story.paper_numbers() == set()
    assert story.paper_numbers(arxiv_only=False) == {"2612.04045"}
    post = blog.Post(slug="test", date=story.day, key=story.key, abstract=citations,
                     arxiv=["2612.04045"], titles={"2612.04045": "Unrelated paper"})
    post.finish()
    assert post.references == []
    post.abstract += " See also arXiv:2612.04045."
    post.finish()
    assert post.references == [{"id": "arXiv:2612.04045", "title": "Unrelated paper"}]


def test_drop_duplicate_preserves_approved_result(tmp_path):
    cfg = Config()
    cfg.root = tmp_path
    store = Store(tmp_path / "kb.sqlite3")
    meta = {"blog": "duplicate", "blog_approved": 123, "tier": "medium", "tier_why": "All sizes."}
    for name in ("shared", "separate"):
        store.add_node(name=name, kind="theorem", topic="combinatorics",
                       statement=f"theorem {name} : True", proof=":= trivial",
                       status="proved", meta=meta if name == "shared" else {})
    approved = blog.Post(slug="combined", date="2026-12-31", key="OP-1",
                         theorems=["shared"], status="approved")
    blog.save_draft(cfg, approved)
    draft = replace(approved, slug="duplicate", theorems=["shared", "separate"], status="draft")
    blog.save_draft(cfg, draft)
    assert blog.drop(cfg, draft, "overlaps", store) == ["separate"]
    assert store.by_name("shared").meta == {**meta, "blog": "combined"}
    assert store.by_name("separate").meta["not_research"] == "overlaps"
    assert blog.drop(cfg, approved, "withdrawn", store) == ["shared"]
    assert "blog_approved" not in store.by_name("shared").meta


def main() -> int:
    tmp = Path(tempfile.mkdtemp(prefix="aftd-blog-"))
    minima, min_words = blog.MINIMA, blog.MIN_WORDS
    blog.MINIMA, blog.MIN_WORDS = {}, 0  # the posts here are short; section 2 checks the minima
    cfg = Config()
    cfg.db_path = tmp / "kb.sqlite3"
    cfg.root = tmp
    cfg.weekly_review = False
    store = Store(cfg.db_path)
    problems = OpenProblems(store)
    now = time.time()

    def node(name, *, ago_days=0.5, **kw):
        n = store.add_node(name=name, kind=kw.pop("kind", "theorem"), topic="fair_division",
                           statement=f"theorem {name} : True", proof=":= trivial",
                           status="proved", **kw)
        when = now - ago_days * 86400
        store.conn.execute("UPDATE nodes SET created_at=?, axioms='propext' WHERE id=?",
                           (when, n.id))
        store.log("kb", "node_proved", n.id, name=name)
        store.conn.execute("UPDATE events SET ts=? WHERE id=(SELECT MAX(id) FROM events)",
                           (when,))
        store.conn.commit()
        return n

    helper = node("helper_one", informal="A helper.")
    ans = node("op_one_answer", informal="The answer.")
    store.add_edge(helper.id, ans.id)
    node("old_answer", ago_days=30, informal="Long ago.", meta={"advance": "an old advance"})
    node("plain_step", informal="Not research-level.")
    node("paper_advance", informal="Beyond the paper.",
         meta={"advance": "goes past the paper's bound", "source": "arXiv:2601.00001"})
    p = problems.add(title="Three agents", statement="Is there an answer?", origin="stated",
                     source="arXiv:2609.10493", rationale="open", topic="fair_division")
    problems.link(p.id, "op_one_answer", "statement")
    store.conn.execute("INSERT INTO scouted_papers (arxiv_id, title, authors, verdict, "
                       "scanned_at) VALUES (?,?,?,?,?)",
                       ("2609.10493", "Three agents", "Ada Lovelace, Alan Turing", "read", now))
    store.conn.commit()

    print("1. stories")
    stories = blog.gather(store, days=7)
    keys = sorted(s.key for s in stories)
    check("one story per entry, else per paper; old and plain results left out",
          keys == [p.ref, "arXiv:2601.00001"], str(keys))
    st = next(s for s in stories if s.key == p.ref)
    check("the story carries its lemmas, its paper's title and authors",
          [d.name for d in st.deps] == ["helper_one"] and st.titles.get("2609.10493")
          == "Three agents" and "Ada Lovelace" in st.authors)
    check("its material shows the entry and the Lean statement",
          "Is there an answer?" in st.render() and "theorem op_one_answer" in st.render())
    # Dated as the News dates it: proved after the 20:00 publish, the next day's.
    from aftd.daemon import window_day
    ids = [n.id for n in st.theorems]
    proved = max(t for (t,) in store.conn.execute(
        "SELECT ts FROM events WHERE kind='node_proved' AND node_id IN (%s)"
        % ",".join("?" * len(ids)), ids))
    check("a story's day is the release its result was proved for",
          st.day == window_day(proved, "20:00"), st.day)
    late = time.mktime(dt.datetime(2026, 10, 27, 21, 13).timetuple())
    check("a result proved at 21:13 on the 27th belongs to the 28th's release",
          window_day(late, "20:00") == "2026-10-28"
          and window_day(late - 2 * 3600, "20:00") == "2026-10-27")

    print("2. the writer's checks")
    test_hexagon_references()
    bad = {**GOOD, "proof": "By `made_up_lemma`, as Ada Lovelace showed in arXiv:2601.99999, "
           "a breakthrough.", "main": "helper_one"}
    llm = ScriptedLLM([bad, GOOD])
    post = blog.BlogWriter(cfg, llm, store, log=lambda *_: None).write(st)
    check("a bad post is refused, the fixed one accepted", post.ok and post.rounds == 2,
          str(post.issues))
    issues = blog.check_post(blog.Post.from_json({**post.to_json(), **bad}))
    text = " ".join(issues)
    text4 = " ".join(blog.check_post(blog.Post.from_json({**post.to_json(), "proof": "It is $x, not $y$."})))
    check("an unclosed formula is refused", "not closed" in text4, text4)
    bad2 = {**bad, "discussion": "All results are in the knowledge base."}
    text2 = " ".join(blog.check_post(blog.Post.from_json({**post.to_json(), **bad2})))
    check("refused for the site's reserved words", "reserves" in text2, text2)
    for what in ("made_up_lemma", "2601.99999", "Ada Lovelace", "breakthrough", "main"):
        check(f"refused for {what}", what in text, text)
    check("declarations and references are computed from the prose",
          post.declarations == ["op_one_answer", "helper_one"]
          and post.references == [{"id": "arXiv:2609.10493", "title": "Three agents"}],
          f"{post.declarations} {post.references}")

    blog.MINIMA, blog.MIN_WORDS = minima, min_words
    text3 = " ".join(blog.check_post(post))
    check("a post as short as a note is sent back to say more", "at least" in text3, text3)
    blog.MINIMA, blog.MIN_WORDS = {}, 0

    print("3. drafts, approval")
    cfg.blog_days = 7
    real = blog.BlogWriter.write
    blog.BlogWriter.write = lambda self, s: (setattr(self, "_x", 1), post if s.slug == post.slug
                                             else blog.Post(slug=s.slug, date=s.day, key=s.key,
                                                            theorems=[n.name for n in s.theorems],
                                                            issues=["unfixed"]))[1]
    try:
        made = blog.draft_all(cfg, store, None, log=lambda *_: None)
        check("a draft for each story, not on the site yet",
              len(made) == 2 and not (tmp / blog.BLOG_DIR).exists())
        check("its theorems are marked, so a story is drafted once",
              store.by_name("op_one_answer").meta.get("blog") == post.slug
              and blog.draft_all(cfg, store, None, log=lambda *_: None) == [])
        late = node("op_one_later", informal="A later answer.")
        problems.link(p.id, "op_one_later", "statement")
        made = blog.draft_all(cfg, store, None, log=lambda *_: None)
        check("a later result on an entry with a post that day gets its own post",
              [m.slug for m in made] == [post.slug + "-2"]
              and store.by_name(late.name).meta.get("blog") == post.slug + "-2",
              str([m.slug for m in made]))
        store.update(late.id, meta={})
        check("a result already in a post is marked, not drafted again",
              blog.draft_all(cfg, store, None, log=lambda *_: None) == []
              and store.by_name(late.name).meta.get("blog") == post.slug + "-2")
    finally:
        blog.BlogWriter.write = real
    d = blog.load(cfg, post.slug)
    d.proof = "By `made_up_lemma`."
    try:
        blog.approve(cfg, store, d, by="Claude Code")
        check("an edited draft is checked again", False)
    except ValueError as e:
        check("an edited draft is checked again", "made_up_lemma" in str(e), str(e))
    d = blog.load(cfg, post.slug)
    zh = {k: "这是中文的翻译文字，" * 4 for k in ("title", *blog.SECTIONS)}
    zh["result"] = "主要定理 `op_one_answer` 成立。" + "这是中文的翻译文字，" * 4
    zh["proof"] = "由 `helper_one` 推出。" + "这是中文的翻译文字，" * 4
    zh["abstract"] = "arXiv:2609.10493 的问题得到回答。" + "这是中文的翻译文字，" * 4
    zh["introduction"] = "问题来自 arXiv:2609.10493。" + "这是中文的翻译文字，" * 4
    zh["preliminaries"] = "定义 1。答案是 $x = 3$。" + "这是中文的翻译文字，" * 4
    issues_zh = " ".join(blog.check_zh({**zh, "preliminaries": "定义 1。答案是 47。"}, d))
    check("a translation that drops a formula or adds a number is refused",
          "formulas" in issues_zh and "numbers" in issues_zh, issues_zh)
    d.tier = ""
    try:
        blog.approve(cfg, store, d, by="Claude Code")
        check("a post without a tier is not approved", False)
    except ValueError as e:
        check("a post without a tier is not approved", "no tier" in str(e), str(e))
    d = blog.load(cfg, post.slug)
    path = blog.approve(cfg, store, d, by="Claude Code", llm=ScriptedLLM([zh]),
                        log=lambda *_: None, tier="low", tier_why="One case of the family.")
    pub = json.loads(path.read_text())
    check("the reviewer's tier goes on the site and on the theorem",
          pub["tier"] == "low" and pub["tier_why"] == "One case of the family."
          and store.by_name("op_one_answer").meta.get("tier") == "low", str(pub.get("tier")))
    from aftd.daemon import window_day as _wd
    approved_at = float(store.by_name("op_one_answer").meta["blog_approved"])
    check("an approved post is dated by the release that announces it",
          pub["date"] == _wd(approved_at, cfg.daemon_publish)
          == blog.load(cfg, post.slug).date, pub["date"])
    check("approval adds the checked Chinese version", pub.get("zh", {}).get("proof") == zh["proof"],
          str(pub.get("zh"))[:200])
    check("approved: on the site, without the checks' bookkeeping",
          pub["status"] == "approved" and pub["reviewed_by"] == "Claude Code"
          and "authors" not in pub and "allowed" not in pub
          and blog.load(cfg, post.slug).status == "approved")
    worded = blog._write_public(cfg, replace(blog.load(cfg, post.slug),
                                             research=["the knowledge base had none"]))
    check("the site gets its own word, knowledgebase, never the two-word name",
          json.loads(worded.read_text())["research"] == ["the knowledgebase had none"])
    blog.set_tier(cfg, store, blog.load(cfg, post.slug), "medium", "All n, not one case.")
    check("an approved post is re-rated on the site and on the theorem",
          json.loads(path.read_text())["tier"] == "medium"
          and store.by_name("op_one_answer").meta.get("tier") == "medium"
          and blog.load(cfg, post.slug).tier == "medium")
    check("a tweet too long, with LaTeX, a link or hype is refused",
          len(blog.check_tweet("$x$ breakthrough https://a.b " + "y" * 280)) == 4
          and blog.check_tweet("") and blog.check_tweet("y" * 256)
          and not blog.check_tweet("y" * 255))
    from aftd.cli import cmd_blog
    ask = dict(action="tier", slug=post.slug, tier="top", tier_why="Settles it.", why="")
    refused = cmd_blog(types.SimpleNamespace(**ask, tweet=""), cfg)
    check("a result is not rated top without its tweet",
          refused == 1 and blog.load(cfg, post.slug).tier == "medium")
    rated = cmd_blog(types.SimpleNamespace(**ask, tweet="All n are settled."), cfg)
    waiting = blog.tweets_waiting(cfg)
    check("rated top with its tweet: on the list, and not in the site's file",
          rated == 0 and [w.slug for w in waiting] == [post.slug]
          and f"/blog/{post.slug}/" in blog.tweet_text(waiting[0])
          and "tweet" not in json.loads(path.read_text()))
    cmd_blog(types.SimpleNamespace(action="tweeted", slug=post.slug, why="", tweet=""), cfg)
    check("a posted tweet leaves the list", blog.tweets_waiting(cfg) == [])
    from aftd.kb.research import announced, problem_links
    links = problem_links(problems)
    check("announced as research-level once its post is approved, not before",
          announced(store.by_name("op_one_answer"), links)
          and not announced(store.by_name("paper_advance"), links))
    blog.drop(cfg, blog.load(cfg, post.slug), "not research-level after all", store)
    check("an approved post dropped comes off the site, unannounced and untiered",
          not path.exists() and not announced(store.by_name("op_one_answer"), links)
          and "tier" not in store.by_name("op_one_answer").meta
          and blog.load(cfg, post.slug).status == "dropped")
    other = next(x for x in blog.all_posts(cfg) if x.key != p.ref)
    news = tmp / "platform" / "web" / "news.json"
    news.parent.mkdir(parents=True, exist_ok=True)
    news.write_text(json.dumps({"entries": [{"date": other.date, "kind": "daily",
        "title": "Daily reading: 1 research-level, 2 proved, 0 open",
        "body": "Research-level results today: 1. goes past the paper's bound.\n\nRead.\n\n"
                "Research-level. `paper_advance`: Beyond the paper. — goes past the paper's bound"
                "\n\nProved. `plain_step`: Not research-level."}]}))
    names = blog.drop(cfg, other, "covered elsewhere", store)
    check("a dropped draft stays dropped, with why",
          blog.load(cfg, other.slug).status == "dropped"
          and blog.load(cfg, other.slug).note == "covered elsewhere")
    from aftd.daily import unmark_news
    from aftd.kb.research import research_note
    check("and its theorems are no longer research-level",
          names == ["paper_advance"] and not research_note(
              store.by_name("paper_advance"), problem_links(problems)), str(names))
    check("the day's News entry says so", unmark_news(tmp, other.date, names))
    e = json.loads(news.read_text())["entries"][0]
    check("count, opening line and paragraph follow",
          e["title"].startswith("Daily reading: 0 research-level")
          and e["body"].startswith("No research-level result today")
          and "Proved. `paper_advance`: Beyond the paper.\n" in e["body"]
          and "— goes past" not in e["body"], e["body"])

    print("4. without Claude Code")
    node("lone_result", informal="Alone.", meta={"advance": "a lone advance"})
    cfg.claude_code = False
    lone = next(s for s in blog.gather(store, days=7) if s.key == "lone_result")
    cfg.blog_chinese = False
    good = {**GOOD, "abstract": "Alone.", "introduction": "Alone.", "result": "`lone_result`.",
            "proof": "Directly.", "main": "lone_result"}
    made = blog.draft_all(cfg, store, ScriptedLLM([good]), log=lambda *_: None)
    check("a post that passed is approved at once",
          [x.status for x in made] == ["approved"] and (tmp / blog.BLOG_DIR /
                                                       f"{lone.slug}.json").is_file())

    print("5. a dropped post, counted in posts")
    from aftd.daily import unmark_news
    news = tmp / "platform" / "web" / "news.json"
    body = ["Research-level results today: 2 (3 theorems). x; y. note",
            "Research-level. `t_a`: A. — x", "Research-level. `t_b`: B. — x",
            "Research-level. `t_c`: C. — y"]
    news.write_text(json.dumps({"entries": [{
        "date": "2026-10-28", "kind": "daily", "title": "Daily reading: 2 research-level, 9 proved, 0 open",
        "body": "\n\n".join(body), "research": {"results": 2, "theorems": 3}}]}))
    check("dropping a post of two theorems takes one result off", unmark_news(tmp, "2026-10-28", ["t_a", "t_b"]))
    e = json.loads(news.read_text())["entries"][0]
    check("title, opening line and counts follow",
          e["title"].startswith("Daily reading: 1 research-level, ")
          and e["body"].startswith("Research-level results today: 1. y. ")
          and e["research"] == {"results": 1, "theorems": 1}, e["title"] + " | " + e["body"][:100])

    print(f"\n{'ALL PASSED' if not FAILS else str(FAILS) + ' FAILED'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
