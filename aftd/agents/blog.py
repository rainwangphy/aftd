"""The research blog: research-level results, written up as a short paper.

    aftd blog draft [--days N]          # a post for each story without one
    aftd blog list [--all]
    aftd blog show SLUG                 # the draft, and the file to edit
    aftd blog approve SLUG [--by NAME]  # checked again, then on the site
    aftd blog drop SLUG --why TEXT
    aftd blog tweets                    # the top results' tweets not yet posted

The day's News gives a research-level result one line (kb/research.py says
which results are). A reader who wants to know what was asked, what was known,
what is new and how the proof goes needs a post, laid out as a paper is:
abstract, introduction, main result, proof, discussion, references. There is
one post per story: the research-level results proved in the last
`blog_days` days that bear on one open-problem entry, or else on one paper,
or else the one result.

*Built from what Lean accepted.* `gather` assembles each story's material in
code: the theorems with their English, Lean statements, research notes and
the interpreter's explanations; the lemmas they rest on; the entry they bear
on, with its paper's words; the cited papers' titles. The model writes the
prose only. The references are computed from it, and the Lean statement the
post shows is put in by the site from the knowledgebase.

*Checked before it is kept.* `submit_post` refuses a post that leaves a
section empty, runs past a section's word limit, names a declaration outside
its material, cites an arXiv number the material lacks, names a researcher or
claims priority; a second model call then reads it against the material, and
each problem it backs with an exact quote goes back too (as for the weekly
report).

*Reviewed before it is shown.* A post is first a draft, in
`state/blog/<slug>.json`, not on the site. Claude Code reads the drafts in its
daily run, edits what is wrong in the file and approves or drops each; an
approved post is written to `platform/web/blog/<slug>.json`, and the next
publish puts it on the site. Without Claude Code (`claude_code: false`) a post
that passed its checks is approved at once.

*A tweet for every top result* (the user, 2026-12-22). Whoever rates a result
top writes its tweet (`--tweet`); `check_tweet` holds it to X's length and to
the blog's rules. Nothing here posts it: `aftd blog tweets` lists the ones
waiting, each with a link that opens X with the text filled in, and
`aftd blog tweeted SLUG` takes one off the list.
"""

from __future__ import annotations

import datetime as dt
import json
import re
import time
from dataclasses import asdict, dataclass, field, replace
from pathlib import Path
from typing import Any

from ..config import Config
from ..kb import Node, Store
from ..kb.research import TIERS, tier_rules
from .base import Agent, Tool, ToolOutcome
from .interpreter import Interpretation, interpreter_spec
from .prompts import BLOG_REVIEW_SYSTEM, BLOG_SYSTEM, BLOG_ZH_SYSTEM
from .weekly import (_ARXIV, _CJK, _HYPE, _ZH_HYPE, _clean, _source_of, _words, _zh_numbers,
                     site_words)

BLOG_DIR = Path("platform") / "web" / "blog"
FORMAT = 2
SITE = "https://rainwangphy.github.io/aftd-platform/"
TWEET_MAX = 280
TWEET_LINK = 23  # what X counts for a link, whatever its length
SECTIONS = ("abstract", "introduction", "preliminaries", "result", "proof", "discussion")
LIMITS = {"title": 22, "abstract": 250, "introduction": 900, "preliminaries": 900,
          "result": 700, "proof": 1800, "discussion": 700}
# A post is a short paper, not a note: below these it is sent back to say
# more of what the material holds.
MINIMA = {"introduction": 250, "preliminaries": 150, "proof": 450}
MIN_WORDS = 1800
PROOF_CHARS = 6000  # the main theorem's Lean proof, as the material shows it
_STR = {"type": "string"}
_SCHEMA = {
    "type": "object",
    "properties": {
        "title": {**_STR, "description": f"at most {LIMITS['title']} words"},
        **{k: {**_STR, "description": f"at most {LIMITS[k]} words"} for k in SECTIONS},
        "main": {**_STR, "description": "the Lean name of the main theorem"},
        "tier": {"type": "string", "enum": list(TIERS),
                 "description": "how much the result weighs, by these rules -- claim no "
                                "more than it does:\n" + tier_rules()},
        "tier_why": {**_STR, "description": "one sentence: why this tier and not the next "
                                            "one up"},
    },
    "required": ["title", *SECTIONS, "main", "tier", "tier_why"],
}
_REVIEW_SCHEMA = {
    "type": "object",
    "properties": {"problems": {"type": "array", "items": {
        "type": "object",
        "properties": {"section": _STR, "problem": _STR,
                       "quote": {**_STR, "description": "the material's sentence, verbatim"}},
        "required": ["section", "problem", "quote"]}}},
    "required": ["problems"],
}
# A backticked name that looks like one of ours: snake_case, maybe qualified.
_DECL = re.compile(r"`([A-Za-z][\w.']*_[\w.']*)`")
_OLD_NAMES = re.compile(r"[Kk]nowledge[\s-]+[Bb]ase|Verified results|All results")
_HEXAGON_PREFIX = re.compile(r"\bhexagon(?:math\.org/(?:pdf/)?|\s*:\s*|\s+)$", re.I)


def _paper_numbers(text: str, *, arxiv_only: bool = True) -> set[str]:
    """Hexagon uses the same numbers. Check them against the material too,
    but never look up an arXiv title or link for a Hexagon citation."""
    return {m[1] for m in _ARXIV.finditer(text)
            if not arxiv_only or not _HEXAGON_PREFIX.search(text, 0, m.start())}


def blog_spec(cfg: Config):
    """The interpreter's model, with room to think and then write a short
    paper in one tool call: at 16k tokens the thinking used it all up."""
    spec = interpreter_spec(cfg)
    return replace(spec, max_tokens=max(spec.max_tokens, 48000))


def drafts_dir(cfg: Config) -> Path:
    return cfg.root / "state" / "blog"


def slugify(text: str) -> str:
    return re.sub(r"[^a-z0-9]+", "-", text.lower()).strip("-")[:60].rstrip("-")


# ---------------------------------------------------------------- material
@dataclass
class Story:
    key: str  # OP-n, arXiv:..., or the theorem's name
    day: str  # when its newest result was first proved
    theorems: list[Node]
    notes: dict[str, str]  # theorem -> why it is research-level
    deps: list[Node] = field(default_factory=list)
    earlier: list[Node] = field(default_factory=list)  # the entry's other proved links
    problem: Any = None  # the OpenProblem, when there is one
    titles: dict[str, str] = field(default_factory=dict)  # arXiv id -> title
    authors: set[str] = field(default_factory=set)
    part: int = 1  # a later post on the same entry and day: -2, -3, ...

    @property
    def slug(self) -> str:
        return f"{self.day}-{slugify(self.key)}" + (f"-{self.part}" if self.part > 1 else "")

    def names(self) -> set[str]:
        return {n.name for n in self.theorems + self.deps + self.earlier}

    def paper_numbers(self, *, arxiv_only: bool = True) -> set[str]:
        ids = set(self.titles)
        for n in self.theorems + self.earlier:
            ids |= _paper_numbers(f"{n.informal} {n.meta.get('source') or ''}", arxiv_only=arxiv_only)
        if self.problem is not None:
            ids |= _paper_numbers(f"{self.problem.source} {self.problem.statement}", arxiv_only=arxiv_only)
        return ids

    def render(self) -> str:
        out: list[str] = []
        p = self.problem
        if p is not None:
            out += [f"### The open-problem entry: {p.ref}, {p.title}", ""]
            src = p.source + (f" — {self.titles.get(p.source.removeprefix('arXiv:'), '')}"
                              if p.source.startswith("arXiv:") else "")
            out += [f"Source: {src}" + (f" ({p.cite().removeprefix(p.source + ', ')})"
                                        if p.location else ""),
                    f"Question: {p.statement}"]
            if p.quote:
                out.append(f"The paper's words: {p.quote}")
            if p.rationale:
                out.append(f"Why it is open and worth it: {p.rationale}")
            out.append("")
        out += ["### The research-level results", ""]
        for n in self.theorems:
            out += [f"`{n.name}` -- research-level because: {self.notes[n.name]}",
                    f"English: {n.informal}"]
            if n.meta.get("source"):
                out.append(f"Source as cited: {' '.join(str(n.meta['source']).split())}")
            if n.meta.get("provenance"):
                out.append(f"Provenance: {n.meta['provenance']}")
            out += ["Lean statement:", "```lean", n.statement.strip(), "```"]
            proof = n.proof.strip()
            if proof:
                if len(proof) > PROOF_CHARS:
                    proof = proof[:PROOF_CHARS] + "\n  -- ... (the rest of the proof)"
                out += ["Lean proof:", "```lean", proof, "```"]
            it = Interpretation.of(n)
            if it is not None and it.ok:
                out.append(f"How the proof goes: {it.summary}")
                out += [f"  - {s.claim}: {s.explanation}" for s in it.steps]
                out += [f"  caveat: {c}" for c in it.caveats]
            out.append("")
        defs = [n for n in self.deps if n.kind not in ("theorem", "lemma")]
        lemmas = [n for n in self.deps if n.kind in ("theorem", "lemma")]
        if defs:
            out += ["### The definitions they use", ""]
            for n in defs:
                out += [f"`{n.name}`: {' '.join(n.informal.split())}", "```lean",
                        n.source().strip()[:1500], "```"]
            out.append("")
        if lemmas:
            out += ["### The lemmas they rest on", ""]
            for n in lemmas:
                out += [f"`{n.name}`: {' '.join(n.informal.split())}", "```lean",
                        n.statement.strip(), "```"]
            out.append("")
        if self.earlier:
            out += ["### Results on the same entry proved earlier", ""]
            out += [f"`{n.name}`: {' '.join(n.informal.split())}" for n in self.earlier]
            out.append("")
        if self.titles:
            out += ["### Papers", ""]
            out += [f"arXiv:{a} — {t}" for a, t in sorted(self.titles.items())]
        return "\n".join(out).strip() + "\n"


def gather(store: Store, *, days: int = 7, now: float | None = None,
           include_posted: bool = False, publish_at: str = "20:00") -> list[Story]:
    """The stories with no post yet: research-level results first proved in
    the last `days` days, grouped by the entry, else the paper, they bear on.
    A story's day (its slug's, and its draft's date) is the release its last
    result was proved for -- proved after `publish_at`, the next day's; the
    post is dated again when approved (`approve`), by the release that
    announces it. On 28 October two results announced that day had posts
    dated the 27th."""
    from ..daemon import window_day
    from ..kb import OpenProblems
    from ..kb.research import problem_links, research_note

    now = now or time.time()
    problems = OpenProblems(store)
    links = problem_links(problems)
    first = dict(store.conn.execute(
        "SELECT node_id, MIN(ts) FROM events WHERE kind='node_proved' "
        "AND node_id IS NOT NULL GROUP BY node_id"))
    groups: dict[str, list[tuple[Node, float, str]]] = {}
    for n in store.nodes(status="proved"):
        if n.kind != "theorem" or n.meta.get("lean_from") or not _clean(n):
            continue
        if n.meta.get("blog") and not include_posted:
            continue
        ts = first.get(n.id, n.created_at)
        if ts < now - days * 86400:
            continue
        note = research_note(n, links)
        if not note:
            continue
        key = links.get(n.name, ("", "", ""))[0] or _source_of(n, problems) or n.name
        groups.setdefault(key, []).append((n, ts, note))

    papers = {r["arxiv_id"]: r for r in store.conn.execute(
        "SELECT arxiv_id, title, authors FROM scouted_papers")}
    stories = []
    for key, items in groups.items():
        items.sort(key=lambda x: (x[0].proved_seq, x[0].name))
        theorems = [n for n, _, _ in items]
        st = Story(key=key, day=window_day(max(t for _, t, _ in items), publish_at),
                   theorems=theorems, notes={n.name: why for n, _, why in items})
        if key.startswith("OP-"):
            st.problem = problems.get(key)
        have = {n.name for n in theorems}
        if st.problem is not None:
            for l in st.problem.links:
                m = store.by_name(l.get("node", ""))
                if m and m.status == "proved" and m.name not in have and len(st.earlier) < 10:
                    st.earlier.append(m)
                    have.add(m.name)
        for n in theorems:
            for d in store.direct_deps(n.id):
                if d.status == "proved" and d.name not in have and len(st.deps) < 16:
                    st.deps.append(d)
                    have.add(d.name)
        for aid in st.paper_numbers():
            r = papers.get(aid)
            if r is not None:
                st.titles[aid] = " ".join(str(r["title"]).split())
                st.authors |= {" ".join(a.split()) for a in str(r["authors"]).split(",")
                               if " " in a.strip()}
        if st.problem is not None and st.problem.source_title:
            aid = st.problem.source.removeprefix("arXiv:")
            if _ARXIV.fullmatch(aid):
                st.titles.setdefault(aid, st.problem.source_title)
        stories.append(st)
    return sorted(stories, key=lambda s: (s.day, s.key))


# -------------------------------------------------------------------- post
@dataclass
class Post:
    slug: str
    date: str
    key: str
    title: str = ""
    abstract: str = ""
    introduction: str = ""
    result: str = ""
    proof: str = ""
    discussion: str = ""
    preliminaries: str = ""
    main: str = ""
    theorems: list[str] = field(default_factory=list)  # the story's research-level results
    declarations: list[str] = field(default_factory=list)
    references: list[dict[str, str]] = field(default_factory=list)  # {"id", "title"}
    problem: dict[str, str] = field(default_factory=dict)  # {"ref", "title", "source"}
    research: list[str] = field(default_factory=list)  # the research notes
    tier: str = ""  # low | medium | top (kb/research.py TIERS): the drafter's, then the reviewer's
    tier_why: str = ""
    # A post that merges several results: how many of them have its tier ("3 x
    # medium", the user, 2026-12-28), and whether the home page shows it among
    # the results worth noting (a top one always is).
    tier_count: int = 1
    featured: bool = False
    topic: str = ""
    status: str = "draft"  # draft | approved | dropped
    reviewed_by: str = ""
    note: str = ""  # why it was dropped
    model: str = ""
    drafted: str = ""
    rounds: int = 0
    issues: list[str] = field(default_factory=list)
    # What the checks hold the post to, kept so an edited draft can be checked
    # again without the model: the names and arXiv numbers it may cite, the
    # names it must not print.
    allowed: list[str] = field(default_factory=list)
    arxiv: list[str] = field(default_factory=list)
    authors: list[str] = field(default_factory=list)
    titles: dict[str, str] = field(default_factory=dict)
    zh: dict[str, str] = field(default_factory=dict)  # the Chinese version, once approved
    tweet: str = ""  # a top result's, without its link (`tweet_text` adds it)
    tweeted: str = ""  # the day it was posted, or why it will not be
    format: int = FORMAT

    @property
    def ok(self) -> bool:
        return not self.issues

    def prose(self) -> str:
        return "\n\n".join([self.title, *(getattr(self, k) for k in SECTIONS)])

    def to_json(self) -> dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_json(cls, d: dict[str, Any]) -> "Post":
        return cls(**{k: v for k, v in d.items() if k in cls.__dataclass_fields__})

    def public(self) -> dict[str, Any]:
        """What the site gets: the post, not the checks' bookkeeping."""
        d = self.to_json()
        for k in ("issues", "allowed", "arxiv", "authors", "titles", "note", "rounds",
                  "tweet", "tweeted"):
            d.pop(k)
        return d

    def finish(self) -> None:
        """The declarations and references, computed from the prose."""
        cited = list(dict.fromkeys(_DECL.findall(self.prose())))
        ok = set(self.allowed)
        self.declarations = list(dict.fromkeys(
            [x for x in (self.main, *self.theorems) if x]
            + [x for x in cited if x in ok]))
        ids = sorted(_paper_numbers(self.prose()) & set(self.arxiv))
        if self.problem.get("source", "").startswith("arXiv:"):
            src = self.problem["source"].removeprefix("arXiv:")
            ids = [src, *(i for i in ids if i != src)]
        self.references = [{"id": f"arXiv:{i}", "title": self.titles.get(i, "")} for i in ids]

    def to_markdown(self) -> str:
        out = [f"# {self.title}", "", f"*{self.date} · {self.key} · {self.status}*", "",
               "**Abstract.** " + self.abstract, ""]
        for i, k in enumerate(SECTIONS[1:], 1):
            out += [f"## {i}. {k.capitalize()}", "", getattr(self, k), ""]
        out += ["## Lean declarations", "", *(f"- `{x}`" for x in self.declarations), ""]
        if self.references:
            out += ["## References", "",
                    *(f"- {r['id']} {r['title']}".rstrip() for r in self.references)]
        return "\n".join(out).strip() + "\n"


def check_post(post: Post) -> list[str]:
    """What can be checked without a model; every failure at once."""
    issues: list[str] = []
    for k in ("title", *SECTIONS):
        text = getattr(post, k)
        if not text.strip():
            issues.append(f"the {k} is empty")
        elif _words(text) > LIMITS[k]:
            issues.append(f"the {k} has {_words(text)} words, at most {LIMITS[k]}")
        elif _words(text) < MINIMA.get(k, 0):
            issues.append(f"the {k} has {_words(text)} words, at least {MINIMA[k]}: say "
                          "more of what the material holds")
    total = sum(_words(getattr(post, k)) for k in SECTIONS)
    if total < MIN_WORDS:
        issues.append(f"the post has {total} words, at least {MIN_WORDS}: a short paper, "
                      "not a note. Expand from the material -- the definitions, every step "
                      "of the proof, the lemmas, the source's question -- never by repeating")
    # An unclosed $ shifts every formula after it: the site's math breaks.
    odd = [k for k in ("title", *SECTIONS) for para in re.split(r"\n\s*\n", getattr(post, k))
           if para.replace("$$", "").count("$") % 2]
    if odd:
        issues.append("a formula is not closed: an odd number of $ in a paragraph of the "
                      + ", ".join(sorted(set(odd))))
    allowed = set(post.allowed)
    if post.main not in post.theorems:
        issues.append(f"main {post.main!r} must be one of the research-level results: "
                      + ", ".join(post.theorems))
    prose = post.prose()
    bad = sorted({x for x in _DECL.findall(prose) if x not in allowed})
    if bad:
        issues.append("names that are not declarations in the material: " + ", ".join(bad[:8])
                      + ". Name only the theorems and lemmas the material lists")
    unknown = sorted(set(_ARXIV.findall(prose)) - set(post.arxiv))
    if unknown:
        issues.append("arXiv numbers that are not in the material: " + ", ".join(unknown))
    if re.search(r"\bet al\b", prose, re.I):
        issues.append('"et al." names authors: cite the paper by arXiv number instead')
    named = sorted(a for a in post.authors if a in prose)
    if named:
        issues.append("names researchers (" + ", ".join(named[:5]) + "): cite papers by "
                      "arXiv number, never by author")
    # The site's own naming rule (platform/tests/test_web.py): its CI refuses
    # the page's old names anywhere public.
    old = sorted(set(_OLD_NAMES.findall(prose)))
    if old:
        issues.append("words the site reserves (" + ", ".join(old) + "): write "
                      '"knowledgebase" as one word, and "every result" or "these results"')
    hype = sorted({x.lower() for x in _HYPE.findall(prose)})
    if hype:
        issues.append("claims of priority or importance (" + ", ".join(hype) + "): say "
                      "what was shown, not how notable it is")
    return issues


def check_tweet(text: str) -> list[str]:
    """What X or a reader would trip on; every failure at once."""
    text = text.strip()
    if not text:
        return ["the tweet is empty"]
    issues: list[str] = []
    # X counts two for a character outside its Latin and punctuation ranges.
    size = TWEET_LINK + 2 + sum(
        1 if ord(c) <= 0x10FF or 0x2000 <= ord(c) <= 0x200D or 0x2010 <= ord(c) <= 0x201F
        or 0x2032 <= ord(c) <= 0x2037 else 2 for c in text)
    if size > TWEET_MAX:
        issues.append(f"the tweet counts {size} on X with its link, at most {TWEET_MAX}")
    if re.search(r"https?://|www\.", text):
        issues.append("leave the link out: the post's own is added")
    if re.search(r"[$\\`]|\w[_^]\{", text):
        issues.append("X shows no LaTeX or code: write the formula in plain characters")
    if re.search(r"(?<!\w)[@#]\w", text):
        issues.append("no @mentions and no hashtags")
    hype = sorted({x.lower() for x in _HYPE.findall(text)})
    if hype:
        issues.append("claims of priority or importance (" + ", ".join(hype) + ")")
    return issues


def tweet_text(post: Post) -> str:
    return f"{post.tweet.strip()}\n\n{SITE}blog/{post.slug}/"


def tweet_link(post: Post) -> str:
    """Opens X with the tweet filled in; whoever is signed in there posts it."""
    from urllib.parse import quote
    return "https://x.com/intent/post?text=" + quote(tweet_text(post), safe="")


def set_tweet(cfg: Config, post: Post, text: str) -> None:
    if issues := check_tweet(text):
        raise ValueError("; ".join(issues))
    post.tweet = text.strip()
    save_draft(cfg, post)


def tweets_waiting(cfg: Config) -> list[Post]:
    """The top results on the site (or going there tonight) not yet tweeted."""
    return [p for p in all_posts(cfg)
            if p.status == "approved" and p.tier == "top" and not p.tweeted]


class BlogReviewer(Agent):
    """Reads a post against its material; reports only what it can quote."""

    name = "blog_review"

    def __init__(self, cfg: Config, llm, store: Store, *, log=None):
        super().__init__(cfg, interpreter_spec(cfg), llm, store, log=log)
        self._found: list[dict] = []
        self._corpus = ""

    def system_prompt(self) -> str:
        return BLOG_REVIEW_SYSTEM

    def tools(self) -> list[Tool]:
        return [Tool("submit_review", "Submit the problems found, each with an exact quote "
                     "from the material; an empty list if there are none.",
                     _REVIEW_SCHEMA, self._submit)]

    def _submit(self, a: dict) -> ToolOutcome:
        corpus = " ".join(self._corpus.lower().split())
        self._found = [p for p in a.get("problems") or [] if isinstance(p, dict)
                       and len(q := " ".join(str(p.get("quote", "")).lower().split())
                               .strip(" .\"'")) >= 12 and q in corpus]
        return ToolOutcome("Recorded.", done=True)

    def review(self, post: Post, story: Story) -> list[str]:
        self._corpus = story.render()
        self._found = []
        self.run("### The post\n\n" + post.to_markdown() + "\n\n### The material\n\n"
                 + self._corpus, max_turns=3)
        return [f"review, {p.get('section')}: {' '.join(str(p.get('problem', '')).split())} "
                f"-- the material says: \"{' '.join(str(p.get('quote', '')).split())}\""
                for p in self._found]


class BlogWriter(Agent):
    """Writes one story's post."""

    name = "blog"

    def __init__(self, cfg: Config, llm, store: Store, *, log=None):
        super().__init__(cfg, blog_spec(cfg), llm, store, log=log)
        self._post: Post | None = None
        self._story: Story | None = None

    def system_prompt(self) -> str:
        return BLOG_SYSTEM

    def tools(self) -> list[Tool]:
        return [Tool("submit_post", "Submit the whole post. It is checked mechanically "
                     "(sections, word limits, names, arXiv numbers, no researchers named, "
                     "no claims of priority) and then read against the material; a refused "
                     "post comes back with every reason.", _SCHEMA, self._submit)]

    def _submit(self, a: dict) -> ToolOutcome:
        post, story = self._post, self._story
        assert post is not None and story is not None, "submit_post outside write()"
        post.rounds += 1
        for k in ("title", *SECTIONS):
            setattr(post, k, str(a.get(k) or "").strip())
        post.main = str(a.get("main") or "").strip().strip("`")
        t = str(a.get("tier") or "").strip().lower()
        post.tier = t if t in TIERS else ""
        post.tier_why = " ".join(str(a.get("tier_why") or "").split())
        post.finish()
        post.issues = check_post(post)
        if not post.issues and self.cfg.weekly_review:
            post.issues = BlogReviewer(self.cfg, self.llm, self.store,
                                       log=self.log).review(post, story)
        if not post.issues:
            return ToolOutcome("Accepted.", done=True, result=post)
        self.log(f"blog: {post.slug}: submission {post.rounds} failed {len(post.issues)} check(s)")
        if post.rounds >= max(1, self.cfg.blog_max_rounds):
            return ToolOutcome("Recorded with unresolved issues.", done=True, result=post)
        return ToolOutcome("Refused -- the post failed these checks:\n"
                           + "\n".join(f"- {x}" for x in post.issues)
                           + "\n\nFix all of them and call `submit_post` again with the whole "
                           "post.", is_error=True)

    def write(self, story: Story) -> Post:
        p = story.problem
        post = Post(
            slug=story.slug, date=story.day, key=story.key, model=self.spec.model,
            drafted=dt.date.today().isoformat(), topic=story.theorems[0].topic,
            problem={"ref": p.ref, "title": p.title, "source": p.source} if p is not None else {},
            theorems=[n.name for n in story.theorems],
            research=[story.notes[n.name] for n in story.theorems],
            allowed=sorted(story.names()), arxiv=sorted(story.paper_numbers(arxiv_only=False)),
            authors=sorted(story.authors), titles=dict(story.titles),
        )
        self._post, self._story = post, story
        run = self.run(story.render(), max_turns=self.cfg.blog_max_rounds + 2)
        if not run.ok and not post.rounds:
            post.issues = [f"no post was submitted ({run.reason})"]
        return post


# ------------------------------------------------------------------ Chinese
_MATH = re.compile(r"\$\$.+?\$\$|\$[^$]+\$", re.S)
_ZH_SCHEMA = {
    "type": "object",
    "properties": {k: {**_STR, "description": "in Chinese"} for k in ("title", *SECTIONS)},
    "required": ["title", *SECTIONS],
}


def check_zh(z: dict[str, str], post: Post) -> list[str]:
    """The Chinese says what the checked English says: every section, the same
    formulas, Lean names, arXiv numbers and numbers, nobody named."""
    issues = [f"the {k} is empty" for k in ("title", *SECTIONS) if not z.get(k, "").strip()]
    en = post.prose()
    zh = "\n\n".join(z.get(k, "") for k in ("title", *SECTIONS))
    if len(_CJK.findall(zh)) < 100:
        issues.append("it is not in Chinese")
    for what, got, want in (
        ("formulas", set(_MATH.findall(zh)), set(_MATH.findall(en))),
        ("Lean names", set(_DECL.findall(zh)), set(_DECL.findall(en))),
        ("arXiv numbers", set(_ARXIV.findall(zh)), set(_ARXIV.findall(en))),
    ):
        if got - want:
            issues.append(f"{what} the English does not have: " + ", ".join(sorted(got - want)[:6]))
        if want - got:
            issues.append(f"{what} of the English left out (keep them exactly): "
                          + ", ".join(sorted(want - got)[:6]))
    extra = _zh_numbers(_MATH.sub(" ", zh)) - _zh_numbers(en)
    if extra:
        issues.append("numbers the English does not have: " + ", ".join(sorted(extra)[:8]))
    named = sorted(a for a in post.authors if a in zh)
    if named or re.search(r"\bet al\b|等人", zh):
        issues.append("names researchers: cite papers by arXiv number only")
    hype = sorted(set(_ZH_HYPE.findall(zh)))
    if hype:
        issues.append("claims of priority or importance (" + ", ".join(hype) + ")")
    return issues


class BlogTranslator(Agent):
    """The approved post in Chinese, checked against the English."""

    name = "blog_zh"

    def __init__(self, cfg: Config, llm, store: Store, *, log=None):
        super().__init__(cfg, blog_spec(cfg), llm, store, log=log)
        self._post: Post | None = None
        self._zh: dict[str, str] = {}
        self._rounds = 0

    def system_prompt(self) -> str:
        return BLOG_ZH_SYSTEM

    def tools(self) -> list[Tool]:
        return [Tool("submit_translation", "Submit the whole Chinese version. It is checked "
                     "against the English: the same formulas, Lean names, arXiv numbers and "
                     "numbers; nobody named.", _ZH_SCHEMA, self._submit)]

    def _submit(self, a: dict) -> ToolOutcome:
        assert self._post is not None
        self._rounds += 1
        z = {k: str(a.get(k) or "").strip() for k in ("title", *SECTIONS)}
        issues = check_zh(z, self._post)
        if not issues:
            self._zh = z
            return ToolOutcome("Accepted.", done=True, result=z)
        if self._rounds >= max(1, self.cfg.blog_max_rounds):
            return ToolOutcome("Not accepted.", done=True)
        return ToolOutcome("Refused -- fix all of these and submit the whole version again:\n"
                           + "\n".join(f"- {x}" for x in issues), is_error=True)

    def translate(self, post: Post) -> dict[str, str]:
        self._post, self._zh, self._rounds = post, {}, 0
        en = {k: getattr(post, k) for k in ("title", *SECTIONS)}
        self.run(json.dumps(en, ensure_ascii=False, indent=1),
                 max_turns=self.cfg.blog_max_rounds + 2)
        return self._zh


# ------------------------------------------------------------------- files
def load(cfg: Config, slug: str) -> Post | None:
    path = drafts_dir(cfg) / f"{slug}.json"
    return Post.from_json(json.loads(path.read_text(encoding="utf-8"))) if path.is_file() else None


def all_posts(cfg: Config) -> list[Post]:
    d = drafts_dir(cfg)
    return [Post.from_json(json.loads(f.read_text(encoding="utf-8")))
            for f in sorted(d.glob("*.json"))] if d.is_dir() else []


def save_draft(cfg: Config, post: Post) -> Path:
    path = drafts_dir(cfg) / f"{post.slug}.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(post.to_json(), ensure_ascii=False, indent=1) + "\n",
                    encoding="utf-8")
    return path


def approve(cfg: Config, store: Store, post: Post, by: str, llm=None, log=print,
            tier: str = "", tier_why: str = "") -> Path:
    """Check the post again as it now reads, and put it where the site reads it,
    with its Chinese version when `llm` is given (`blog_chinese`); a version
    that fails its checks is left out, the English published all the same.
    The reviewer's `tier` (with why) replaces the drafter's; one is needed."""
    post.finish()
    if tier:
        post.tier, post.tier_why = tier.strip().lower(), " ".join(tier_why.split()) or post.tier_why
    issues = check_post(post)
    if post.tier not in TIERS:
        issues.append(f"no tier: give one of {', '.join(TIERS)} with --tier (and --tier-why)")
    unproved = [x for x in post.declarations
                if (n := store.by_name(x)) is None or n.status != "proved"]
    if unproved:
        issues.append("not proved in the knowledgebase: " + ", ".join(unproved))
    if issues:
        raise ValueError("; ".join(issues))
    from ..daemon import window_day

    # Dated by the release that announces it: the News lists a result once its
    # post is approved (daily.py, `blog_approved`), so a post approved after
    # the 20:00 publish is the next day's, however early its result was proved.
    now = time.time()
    post.date = window_day(now, cfg.daemon_publish)
    post.status, post.reviewed_by, post.issues = "approved", by, []
    post.zh = {}
    if llm is not None and cfg.blog_chinese:
        post.zh = BlogTranslator(cfg, llm, store, log=log).translate(post) or {}
        if not post.zh:
            log(f"blog: {post.slug}: no Chinese version passed its checks")
    save_draft(cfg, post)
    for name in post.theorems:
        if (n := store.by_name(name)) is not None:
            store.update(n.id, meta={**n.meta, "blog_approved": now,
                                     "tier": post.tier, "tier_why": post.tier_why})
    return _write_public(cfg, post)


def _write_public(cfg: Config, post: Post) -> Path:
    path = cfg.root / BLOG_DIR / f"{post.slug}.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(site_words(post.public()), ensure_ascii=False, indent=1) + "\n",
                    encoding="utf-8")
    return path


def set_tier(cfg: Config, store: Store, post: Post, tier: str, why: str) -> Path | None:
    """Re-rate a post's results: the draft, its theorems and, once approved,
    the post the site shows. Returns the site's file when there is one."""
    tier = tier.strip().lower()
    if tier not in TIERS:
        raise ValueError(f"tier must be one of {', '.join(TIERS)}")
    post.tier, post.tier_why = tier, " ".join(why.split())
    save_draft(cfg, post)
    for name in post.theorems:
        if (n := store.by_name(name)) is not None:
            store.update(n.id, meta={**n.meta, "tier": post.tier, "tier_why": post.tier_why})
    return _write_public(cfg, post) if post.status == "approved" else None


def drop(cfg: Config, post: Post, why: str, store: Store | None = None) -> list[str]:
    """Drop the post, and with it the research-level mark of its theorems
    (`not_research`, kb/research.py): every research-level result has a post,
    so one not worth a post is not research-level. An approved post comes off
    the site with it. Keep results covered by another approved post.
    Return only the names to unmark in the News."""
    was_approved = post.status == "approved"
    post.status, post.note = "dropped", why.strip()
    save_draft(cfg, post)
    if was_approved:
        (cfg.root / BLOG_DIR / f"{post.slug}.json").unlink(missing_ok=True)
    if store is None:
        return []
    covered = {name: p.slug for p in all_posts(cfg) if p.status == "approved" for name in p.theorems}
    names = []
    for name in post.theorems:
        n = store.by_name(name)
        if n is not None:
            if name in covered:
                # A merged result can still link to the draft that first claimed it.
                if n.meta.get("blog") == post.slug:
                    store.update(n.id, meta={**n.meta, "blog": covered[name]})
                continue
            meta = {**n.meta, "not_research": post.note}
            for k in ("blog_approved", "tier", "tier_why"):
                meta.pop(k, None)
            store.update(n.id, meta=meta)
            names.append(name)
    return names


def draft_all(cfg: Config, store: Store, llm, *, days: int | None = None, log=print,
              budget_ok=lambda: True) -> list[Post]:
    """A draft for every story without a post. Its theorems are marked, so a
    story is drafted once; a draft that failed its checks is kept, with its
    issues, for the review to fix or drop. Without Claude Code a post that
    passed is approved at once."""
    posts = []
    for story in gather(store, days=cfg.blog_days if days is None else days,
                        publish_at=cfg.daemon_publish):
        if not budget_ok():
            break
        # A post already has this slug: either it holds these results (drafted,
        # but their marks were lost) or it came before them, on the same entry
        # and day -- then they get a post of their own, never silence.
        names = {n.name for n in story.theorems}
        old = load(cfg, story.slug)
        while old is not None and not names <= set(old.theorems):
            story.part += 1
            old = load(cfg, story.slug)
        if old is not None:
            for n in story.theorems:
                n = store.by_name(n.name) or n
                store.update(n.id, meta={**n.meta, "blog": old.slug})
            continue
        post = BlogWriter(cfg, llm, store, log=log).write(story)
        save_draft(cfg, post)
        for n in story.theorems:
            n = store.by_name(n.name) or n
            store.update(n.id, meta={**n.meta, "blog": post.slug})
        log(f"blog: drafted {post.slug}" + ("" if post.ok else
            f" with {len(post.issues)} unresolved issue(s)"))
        if post.ok and not cfg.claude_code:
            try:
                # No reviewer: the drafter's tier, or the lowest when it gave none.
                approve(cfg, store, post, by="the checks", llm=llm, log=log,
                        tier=post.tier or "low",
                        tier_why=post.tier_why or "no tier proposed; the lowest by default")
                log(f"blog: {post.slug} approved on its checks")
            except ValueError as e:
                log(f"blog: {post.slug} not approved: {e}")
        if cfg.claude_code:
            # Urgent: the result is research-level only once its post is approved.
            from ..kb.inbox import Inbox
            Inbox(store).add("review_post", post.slug, title=post.title, urgent=True,
                             why="a new research-level result's post, to approve or drop",
                             tried="" if post.ok else "unresolved: " + "; ".join(post.issues)[:600],
                             from_agent="blog writer")
        posts.append(post)
    return posts
