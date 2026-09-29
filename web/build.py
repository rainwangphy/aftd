#!/usr/bin/env python3
"""Build the public AFTD site from the knowledge-base snapshot and the issues.

    python3 web/build.py --out _site

Inputs, all under `web/`:

* `data/kb.json` -- written by `scripts/snapshot.py` on the machine that runs
  the loop, and committed. Every declaration the site shows comes from here.
* `data/problems.json` -- written by `fetch_problems.py` from GitHub issues at
  build time. Optional: without it the site simply has no community problems.
* `site.json` -- the repository and branch that every outbound link points at.

Pages:

    index.html                  what this is, what is new, where to start
    results/                    every verified declaration, searchable
    d/<name>/                   one declaration: statement, proof, dependencies,
                                the problem it answers, challenges against it
    problems/                   community problems by status, and what is open
    problems/<number>/          one reviewed problem and what answers it
    submit/                     how to submit a problem or challenge a result

Stdlib only, so CI needs nothing but Python. Everything a submitter wrote is
escaped; nothing unreviewed is published beyond a count.
"""

from __future__ import annotations

import argparse
import html
import json
import re
import shutil
import sys
import time
from pathlib import Path
from urllib.parse import quote, urlencode

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from problems import PROBLEM_LABEL, STATUSES, VERDICT_LABEL, status  # noqa: E402

e = html.escape
_SAFE_NAME = re.compile(r"^[A-Za-z0-9_]+$")

KATEX = "https://cdn.jsdelivr.net/npm/katex@0.16.11/dist"
FONTS = (
    "https://fonts.googleapis.com/css2?family=Archivo:wght@400;500;600;700"
    "&family=JetBrains+Mono:wght@400;500;700"
    "&family=Source+Serif+4:opsz,wght@8..60,400;8..60,600&display=swap"
)


# -------------------------------------------------------------------- model
class Site:
    """Everything the pages are rendered from, with the joins done once."""

    def __init__(self, kb: dict, issues: list[dict], cfg: dict):
        self.kb = kb
        self.cfg = cfg
        self.repo = cfg["repo"]
        self.branch = cfg.get("branch", "master")
        self.gh = f"https://github.com/{self.repo}"
        self.decls = kb["declarations"]
        self.by_name = {d["name"]: d for d in self.decls}
        self.open = kb.get("open") or []
        self.domains = {d["name"]: d for d in kb["domains"]}
        self.topics = {t["name"]: t for d in kb["domains"] for t in d["topics"]}
        self.grants = {g["id"]: g for g in kb.get("grants") or []}

        self.problems = [i for i in issues if i["kind"] == PROBLEM_LABEL]
        self.verdicts = [i for i in issues if i["kind"] == VERDICT_LABEL]
        answers: dict[int, list[dict]] = {}
        for n in self.decls + self.open:
            if n.get("problem") is not None:
                answers.setdefault(n["problem"], []).append(n)
        self.answers = answers
        for p in self.problems:
            p["status"] = status(p, answers.get(p["number"], []))
        self.problem_by_number = {p["number"]: p for p in self.problems}
        self.challenges: dict[str, list[dict]] = {}
        for v in self.verdicts:
            name = v["fields"].get("declaration", "").strip().strip("`")
            if name in self.by_name:
                self.challenges.setdefault(name, []).append(v)

    # Outbound links. GitHub pre-fills an issue form from query parameters
    # named after the form's field ids.
    def new_problem(self) -> str:
        return f"{self.gh}/issues/new?template=problem.yml"

    def new_verdict(self, name: str = "") -> str:
        if not name:
            return f"{self.gh}/issues/new?template=verdict.yml"
        q = urlencode(
            {"template": "verdict.yml", "title": f"[Verdict] {name}", "declaration": name}
        )
        return f"{self.gh}/issues/new?{q}"

    def discussions(self, query: str = "") -> str:
        base = f"{self.gh}/discussions"
        return f"{base}?discussions_q={quote(query)}" if query else base

    def blob(self, path: str) -> str:
        return f"{self.gh}/blob/{self.branch}/{path}"

    def pending_url(self) -> str:
        q = "is:issue is:open label:problem -label:accepted -label:declined"
        return f"{self.gh}/issues?q={quote(q)}"

    def domain_title(self, name: str) -> str:
        d = self.domains.get(name)
        return d["title"] if d else (name or "Other")

    def topic_title(self, name: str) -> str:
        t = self.topics.get(name)
        return t["title"] if t else name


def slug(name: str) -> str:
    """A declaration name as a URL segment. Lean names here are plain
    identifiers; anything else is percent-encoded rather than guessed at."""
    return name if _SAFE_NAME.match(name) else quote(name, safe="")


def day(ts: float | str) -> str:
    if isinstance(ts, str):
        return ts[:10]
    return time.strftime("%d %b %Y", time.gmtime(ts)) if ts else ""


def clip(text: str, n: int) -> str:
    text = " ".join((text or "").split())
    return text if len(text) <= n else text[: n - 1].rsplit(" ", 1)[0] + "…"


def money(x: float, currency: str) -> str:
    sym = {"USD": "$", "EUR": "€", "GBP": "£", "CNY": "¥"}.get(currency)
    return f"{sym}{x:,.2f}" if sym else f"{x:,.2f} {currency}"


# ------------------------------------------------------------------- layout
NAV = [("results/", "Results"), ("problems/", "Problems"), ("submit/", "Submit")]


def page(
    s: Site,
    *,
    title: str,
    root: str,
    active: str,
    body: str,
    description: str = "",
    math: bool = False,
    script: bool = False,
) -> str:
    current = ' aria-current="page"'
    links = "".join(
        f'<a href="{root}{href}"{current if href == active else ""}>{label}</a>'
        for href, label in NAV
    )
    head_math = (
        f'<link rel="stylesheet" href="{KATEX}/katex.min.css">'
        f'<script defer src="{KATEX}/katex.min.js"></script>'
        f'<script defer src="{KATEX}/contrib/auto-render.min.js"></script>'
        if math
        else ""
    )
    tail = f'<script src="{root}static/app.js"></script>' if (script or math) else ""
    full = f"{title} · AFTD" if title != "AFTD" else "AFTD · Open proof, open verdict"
    t = s.kb["totals"]
    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{e(full)}</title>
<meta name="description" content="{e(description or s.cfg.get('description', ''))}">
<link rel="icon" href="{root}static/icon.svg" type="image/svg+xml">
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link rel="stylesheet" href="{FONTS}">
<link rel="stylesheet" href="{root}static/style.css">
{head_math}
</head>
<body>
<header class="site">
  <div class="bar-in">
    <a class="brand" href="{root}index.html">AFTD</a>
    <nav aria-label="Site">{links}
      <a class="ext" href="{e(s.discussions())}">Discuss</a>
      <a class="ext" href="{e(s.gh)}">GitHub</a>
    </nav>
  </div>
</header>
<main class="wrap">
{body}
</main>
<footer class="site">
  <div class="wrap foot-in">
    <p>A declaration is listed only when Lean&nbsp;4 elaborated it against Mathlib
    and <code>#print axioms</code> returned nothing outside
    <code>{e(" · ".join(s.kb["trusted_axioms"]))}</code>. Every one of them
    rebuilds offline from <a href="{e(s.blob("lean/AFTD"))}">the Lean sources</a>
    with <code>lake build</code>.</p>
    <p>Snapshot of {t["declarations"]} declarations taken {e(s.kb["generated"][:10])} ·
    <a href="{e(s.blob("assets/README_AFTD.MD"))}">The programme</a> ·
    <a href="{e(s.gh)}">Source</a> · Take the Lean, use it, build on it.</p>
  </div>
</footer>
{tail}
</body>
</html>
"""


# -------------------------------------------------------------- fragments
def badge(text: str, cls: str = "", title: str = "") -> str:
    t = f' title="{e(title)}"' if title else ""
    return f'<span class="badge {cls}"{t}>{e(text)}</span>'


def status_badge(st: str) -> str:
    return badge(STATUSES.get(st, st), f"st-{st}")


def decl_link(root: str, name: str) -> str:
    return f'<a class="decl" href="{root}d/{slug(name)}/">{e(name)}</a>'


def decl_card(s: Site, d: dict, root: str, *, sig: bool = True) -> str:
    """One declaration in a list: enough to recognise it, one click to the rest."""
    badges = [badge(d["kind"], "kind")]
    if d["clean"]:
        badges.append(badge("verified", "ok", "#print axioms returned only the trusted set"))
    if d.get("problem") is not None:
        badges.append(badge(f"problem #{d['problem']}", "comm"))
    if d.get("explanation"):
        badges.append(badge("explained", "expl", "the proof is explained in words"))
    if s.challenges.get(d["name"]):
        badges.append(badge("challenged", "chal", "someone has questioned this result"))
    hay = " ".join([d["name"], d["informal"], d["topic"], d["statement"]]).lower()
    parts = [
        f'<div class="card-top">{decl_link(root, d["name"])}'
        f'<span class="badges">{"".join(badges)}</span></div>'
    ]
    if d["informal"]:
        parts.append(f'<p class="prose">{e(d["informal"])}</p>')
    if sig:
        parts.append(f'<pre class="sig">{e(d["statement"])}</pre>')
    return (
        f'<article class="card entry" data-q="{e(hay)}" data-domain="{e(d["domain"])}" '
        f'data-kind="{"def" if d["is_def"] else "theorem"}" '
        f'data-community="{"1" if d.get("problem") is not None else "0"}">'
        f'{"".join(parts)}</article>'
    )


def facts(s: Site) -> str:
    t = s.kb["totals"]
    solved = sum(1 for p in s.problems if p["status"] == "proved")
    items = [
        ("verified", f'{t["declarations"]:,}', "hl"),
        ("theorems", f'{t["theorems"]:,}', ""),
        ("definitions", f'{t["definitions"]:,}', ""),
        ("topics", str(t["topics"]), ""),
        ("open statements", str(t["open"]), ""),
        ("community problems solved", str(solved), "comm"),
        ("API spend", money(t["spend"], t["currency"]), ""),
    ]
    return '<div class="facts">' + "".join(
        f'<div class="fact {c}"><span class="k">{e(k)}</span><span class="v">{v}</span></div>'
        for k, v, c in items
    ) + "</div>"


def problem_card(s: Site, p: dict, root: str) -> str:
    f = p["fields"]
    meta = [status_badge(p["status"])]
    if f.get("domain"):
        meta.append(badge(f["domain"], "dom"))
    answered = s.answers.get(p["number"], [])
    ans = ""
    if answered:
        ans = (
            '<p class="answers">Answered by '
            + ", ".join(decl_link(root, n["name"]) if n["name"] in s.by_name
                        else f'<code>{e(n["name"])}</code>' for n in answered)
            + "</p>"
        )
    who = f' · posed by <a href="https://github.com/{e(p["author"])}">@{e(p["author"])}</a>' if p["author"] else ""
    return (
        f'<article class="card problem">'
        f'<div class="card-top"><a class="ptitle" href="{root}problems/{p["number"]}/">'
        f'<span class="num">#{p["number"]}</span> {e(p["title"])}</a>'
        f'<span class="badges">{"".join(meta)}</span></div>'
        f'<p class="prose math">{e(clip(f.get("statement", ""), 420))}</p>'
        f'{ans}<p class="small">opened {e(day(p["created_at"]))}{who}</p></article>'
    )


# ------------------------------------------------------------------- pages
def render_home(s: Site) -> str:
    root = ""
    recent = sorted(s.decls, key=lambda d: (-d["proved_at"], -d["seq"]))[:6]
    shown = [p for p in s.problems if p["status"] not in ("pending", "declined")]
    shown.sort(key=lambda p: (list(STATUSES).index(p["status"]), -p["number"]))
    pending = sum(1 for p in s.problems if p["status"] == "pending")
    if shown:
        probs = "".join(problem_card(s, p, root) for p in shown[:4])
    else:
        probs = (
            '<p class="empty">No community problems yet. '
            f'<a href="{e(s.new_problem())}">Be the first to submit one.</a></p>'
        )
    if pending:
        probs += (
            f'<p class="small">{pending} more submission{"s" if pending != 1 else ""} '
            f'<a href="{e(s.pending_url())}">awaiting review</a>.</p>'
        )
    body = f"""
<section class="hero">
  <h1>Open proof to the community.<br>Open verdict by the community.</h1>
  <p class="lead">AFTD states theorems of the theoretical sciences in Lean&nbsp;4,
  proves them against Mathlib, and publishes whatever Lean accepts &mdash;
  immediately, to everyone, with no paper and no author line. Nothing is here
  because a language model said it was true.</p>
  <div class="cta">
    <a class="btn primary" href="submit/">Submit a problem</a>
    <a class="btn" href="results/">Browse the results</a>
    <a class="btn" href="{e(s.discussions())}">Join the discussion</a>
  </div>
</section>
{facts(s)}
<section class="three">
  <div class="panel">
    <h2>Pose</h2>
    <p>Send a statement from one of the six domains through a GitHub issue. Once
    it is reviewed, the machine formalizes it, checks the formalization says
    what you said, and tries to prove it.</p>
    <a href="submit/">How submitting works &rarr;</a>
  </div>
  <div class="panel">
    <h2>Read</h2>
    <p>Every verified declaration has its own page: the statement in words and
    in Lean, the full proof, what it depends on, what depends on it, and the
    <code>#print axioms</code> verdict.</p>
    <a href="results/">All results &rarr;</a>
  </div>
  <div class="panel">
    <h2>Judge</h2>
    <p>Correctness is settled by Lean. Everything else is yours to dispute: a
    name that claims too much, a statement that is trivial, a definition the
    subject would not recognise.</p>
    <a href="{e(s.new_verdict())}">Challenge a result &rarr;</a>
  </div>
</section>
<section class="split">
  <div>
    <header class="shead"><h2>Community problems</h2><a href="problems/">All problems &rarr;</a></header>
    {probs}
  </div>
  <div>
    <header class="shead"><h2>Recently verified</h2><a href="results/">All results &rarr;</a></header>
    {"".join(decl_card(s, d, root, sig=False) for d in recent)}
  </div>
</section>
<section class="rules">
  <h2>What &ldquo;proved&rdquo; means here</h2>
  <ol>
    <li><strong>Lean elaborates it</strong> against Mathlib, with zero errors.</li>
    <li><strong><code>#print axioms</code> is clean</strong> &mdash; nothing beyond
    <code>propext</code>, <code>Classical.choice</code>, <code>Quot.sound</code>.
    That rules out <code>sorry</code>, <code>native_decide</code> and any axiom an
    agent declared for itself.</li>
    <li><strong>It survives a two-way round trip</strong>: one model reads only the
    Lean and says what it asserts, another reads only the English and formalizes
    it blind; Lean is asked first whether the two agree.</li>
    <li><strong>Its name does not claim more than it proves</strong>, and it does
    not privately re-invent a concept Mathlib already has.</li>
  </ol>
  <p><a href="{e(s.blob("assets/README_AFTD.MD"))}">Read the full programme &rarr;</a></p>
</section>
"""
    return page(s, title="AFTD", root=root, active="", body=body, math=bool(shown))


def render_results(s: Site) -> str:
    root = "../"
    by_dom: dict[str, dict[str, list[dict]]] = {}
    for d in s.decls:
        by_dom.setdefault(d["domain"], {}).setdefault(d["topic"], []).append(d)
    order = [n for n in s.domains if n in by_dom] + sorted(
        n for n in by_dom if n not in s.domains
    )
    sections, chips = [], []
    for dom in order:
        topics = by_dom[dom]
        count = sum(len(v) for v in topics.values())
        chips.append(
            f'<button class="chip" data-filter="domain" data-value="{e(dom)}">'
            f"{e(s.domain_title(dom))} <span>{count}</span></button>"
        )
        blocks = []
        for tname in sorted(topics, key=lambda t: -len(topics[t])):
            ds = topics[tname]
            target = (s.topics.get(tname) or {}).get("target") or 0
            bar = ""
            if target:
                pct = min(100, round(100 * len(ds) / target))
                bar = (
                    f'<span class="meter" title="{len(ds)} of a target of {target}">'
                    f'<span style="width:{pct}%"></span></span>'
                    f'<span class="tnum">{len(ds)}/{target}</span>'
                )
            blocks.append(
                f'<section class="topic" id="t-{e(tname)}"><header class="thead">'
                f"<h3>{e(s.topic_title(tname))}</h3>{bar}</header>"
                + "".join(decl_card(s, d, root) for d in ds)
                + "</section>"
            )
        desc = (s.domains.get(dom) or {}).get("description") or ""
        sections.append(
            f'<section class="domain" id="d-{e(dom)}"><header class="dhead">'
            f'<h2>{e(s.domain_title(dom))}</h2><span class="n">{count}</span></header>'
            + (f'<p class="lede">{e(desc)}</p>' if desc else "")
            + "".join(blocks)
            + "</section>"
        )
    body = f"""
<header class="phead">
  <h1>Verified results</h1>
  <p class="lead">Everything that has got past Lean&nbsp;4 and Mathlib, grouped
  by domain and topic. Within a topic, declarations are listed in the order
  they were proved, so dependencies come first.</p>
</header>
{facts(s)}
<div class="toolbar">
  <label class="vh" for="q">Search declarations</label>
  <input id="q" type="search" placeholder="Search names and statements" autocomplete="off">
  <div class="chips" role="group" aria-label="Kind">
    <button class="chip on" data-filter="kind" data-value="all">All</button>
    <button class="chip" data-filter="kind" data-value="theorem">Theorems</button>
    <button class="chip" data-filter="kind" data-value="def">Definitions</button>
    <button class="chip" data-filter="community" data-value="1" data-toggle>From community problems</button>
  </div>
  <div class="chips" role="group" aria-label="Domain">
    <button class="chip on" data-filter="domain" data-value="all">Every domain</button>
    {"".join(chips)}
  </div>
  <span id="count" aria-live="polite"></span>
</div>
<div id="results">{"".join(sections)}</div>
{render_ack(s)}
"""
    return page(
        s,
        title="Verified results",
        root=root,
        active="results/",
        body=body,
        script=True,
        description=f'{len(s.decls)} machine-verified Lean 4 declarations.',
    )


def render_ack(s: Site) -> str:
    grants = list(s.grants.values())
    if not grants:
        return ""
    cur = s.kb["totals"]["currency"]
    rows = "".join(
        f'<li><span class="name">{e(g["funder"])}</span> '
        f'<span class="small">{money(g["amount"], cur)} given, '
        f'{money(g["spent"], cur)} spent, {g["results"]} result'
        f'{"s" if g["results"] != 1 else ""} carry this name</span></li>'
        for g in grants
    )
    return (
        '<section class="ack"><h2>Acknowledgements</h2><p class="prose">Every '
        "declaration cost tokens to find, to state, to fail at and to prove. These "
        f'people paid for them.</p><ul class="grants">{rows}</ul></section>'
    )


def render_decl(s: Site, d: dict) -> str:
    root = "../../"
    badges = [badge(d["kind"], "kind")]
    if d["clean"]:
        badges.append(badge("verified", "ok"))
    parts = [
        f'<nav class="crumbs"><a href="{root}results/">Results</a> / '
        f'<a href="{root}results/#d-{e(d["domain"])}">{e(s.domain_title(d["domain"]))}</a> / '
        f'<a href="{root}results/#t-{e(d["topic"])}">{e(s.topic_title(d["topic"]))}</a></nav>',
        f'<header class="phead"><h1 class="mono">{e(d["name"])}</h1>'
        f'<div class="badges">{"".join(badges)}</div></header>',
    ]
    if d.get("problem") is not None:
        p = s.problem_by_number.get(d["problem"])
        title = f': {e(p["title"])}' if p else ""
        parts.append(
            f'<p class="note comm">This answers community problem '
            f'<a href="{root}problems/{d["problem"]}/">#{d["problem"]}{title}</a>.</p>'
        )
    if d["informal"]:
        parts.append(f'<p class="prose big">{e(d["informal"])}</p>')
    parts.append(f'<h2>Statement</h2><pre class="sig">{e(d["statement"])}</pre>')
    if d.get("reading"):
        parts.append(
            '<div class="reading"><h3>Read back from the Lean</h3>'
            f'<p class="prose">{e(d["reading"])}</p><p class="small">Written by a '
            "model that saw only the Lean, never the English above. If the two "
            "disagree, that is worth a challenge.</p></div>"
        )
    x = d.get("explanation")
    if x:
        steps = "".join(
            f'<li><p class="claim">{e(st["claim"])}'
            + (' <span class="auto">automation</span>' if st["automation"] else "")
            + f'</p><p class="why">{e(st["explanation"])}</p>'
            + (
                '<p class="uses">uses '
                + ", ".join(f"<code>{e(l)}</code>" for l in st["lemmas"])
                + "</p>"
                if st["lemmas"]
                else ""
            )
            + f'<pre>{e(st["code"])}</pre></li>'
            for st in x["steps"]
        )
        gloss = (
            '<dl class="gloss">'
            + "".join(
                f"<dt><code>{e(k)}</code></dt><dd>{e(v)}</dd>"
                for k, v in x["glossary"].items()
            )
            + "</dl>"
            if x["glossary"]
            else ""
        )
        cav = (
            '<ul class="caveats">' + "".join(f"<li>{e(c)}</li>" for c in x["caveats"]) + "</ul>"
            if x["caveats"]
            else ""
        )
        parts.append(
            f'<h2>The proof, explained</h2><p class="prose">{e(x["summary"])}</p>'
            f'<ol class="steps">{steps}</ol>{gloss}{cav}'
            f'<p class="disclaim">{e(x["disclaimer"])}</p>'
        )
    src_link = (
        f' <a class="small" href="{e(s.blob(d["lean_path"]))}">view module on GitHub</a>'
        if d.get("lean_path")
        else ""
    )
    parts.append(
        f'<h2>Lean source{src_link}</h2><pre class="src">{e(d["source"])}</pre>'
    )
    chips = "".join(
        f'<code class="{"ok" if a in s.kb["trusted_axioms"] else "bad"}">{e(a)}</code>'
        for a in d["axioms"]
    )
    facts_ = [("Axioms", f'<span class="ax">{chips or "none"}</span>')]
    if d["deps"]:
        facts_.append(("Built on", ", ".join(decl_link(root, n) for n in d["deps"])))
    if d["used_by"]:
        facts_.append(("Used by", ", ".join(decl_link(root, n) for n in d["used_by"])))
    if d.get("citation"):
        facts_.append(("Source", e(d["citation"])))
    elif d.get("provenance") == "original":
        facts_.append(("Source", "Proposed by the machine; not transcribed from the literature"))
    facts_.append(("Verified", e(day(d["proved_at"]))))
    g = s.grants.get(d.get("funder") or "")
    if g:
        facts_.append(("Paid for by", e(g["funder"])))
    parts.append(
        '<dl class="kv">'
        + "".join(f"<dt>{k}</dt><dd>{v}</dd>" for k, v in facts_)
        + "</dl>"
    )
    ch = s.challenges.get(d["name"], [])
    if ch:
        items = "".join(
            f'<li><a href="{e(v["url"])}">#{v["number"]} {e(v["title"])}</a> '
            f'{badge(v["state"], "st-" + v["state"])} '
            f'<span class="small">{e(v["fields"].get("reason", ""))}</span></li>'
            for v in ch
        )
        parts.append(f'<h2>Challenges</h2><ul class="list">{items}</ul>')
    parts.append(
        '<div class="actions">'
        f'<a class="btn" href="{e(s.discussions(d["name"]))}">Discuss this result</a>'
        f'<a class="btn" href="{e(s.new_verdict(d["name"]))}">Challenge it</a></div>'
    )
    return page(
        s,
        title=d["name"],
        root=root,
        active="results/",
        body="".join(parts),
        description=clip(d["informal"] or d["statement"], 180),
    )


def render_problems(s: Site) -> str:
    root = "../"
    groups: dict[str, list[dict]] = {k: [] for k in STATUSES}
    for p in sorted(s.problems, key=lambda p: -p["number"]):
        groups[p["status"]].append(p)
    counts = "".join(
        f'<div class="fact st-{k}"><span class="k">{e(v)}</span>'
        f'<span class="v">{len(groups[k])}</span></div>'
        for k, v in STATUSES.items()
    )
    blurbs = {
        "proved": "Formalized, checked against the English, and proved.",
        "stuck": "Formalized, but the prover is stuck. A pointer to the right Mathlib lemma is the most useful thing you can offer.",
        "formalized": "The statement is in the knowledge base and waiting for its proof.",
        "accepted": "Reviewed and queued. The machine has not formalized it yet.",
    }
    secs = []
    for k in ("proved", "stuck", "formalized", "accepted"):
        if not groups[k]:
            continue
        secs.append(
            f'<section class="pgroup" id="{k}"><header class="shead"><h2>{e(STATUSES[k])}</h2>'
            f'<span class="n">{len(groups[k])}</span></header><p class="small">{e(blurbs[k])}</p>'
            + "".join(problem_card(s, p, root) for p in groups[k])
            + "</section>"
        )
    if not secs:
        secs.append(
            '<p class="empty">No reviewed problems yet. '
            f'<a href="{e(s.new_problem())}">Submit the first one.</a></p>'
        )
    if groups["pending"]:
        n = len(groups["pending"])
        secs.append(
            f'<p class="note">{n} submission{"s" if n != 1 else ""} '
            f'<a href="{e(s.pending_url())}">awaiting review on GitHub</a>. '
            "Submissions appear here once a maintainer has read them: every attempt "
            "costs tokens, and the site does not republish unreviewed text.</p>"
        )
    if groups["declined"]:
        items = "".join(
            f'<li><a href="{e(p["url"])}">#{p["number"]} {e(p["title"])}</a></li>'
            for p in groups["declined"]
        )
        secs.append(
            f'<details class="declined"><summary>Declined ({len(groups["declined"])})</summary>'
            f'<p class="small">Out of scope, ill-posed or duplicated. The reason is on each issue.</p>'
            f'<ul class="list">{items}</ul></details>'
        )

    loose = [n for n in s.open if n.get("problem") is None]
    if loose:
        cards = "".join(
            f'<article class="card"><div class="card-top"><code class="decl">{e(n["name"])}</code>'
            f'<span class="badges">{status_badge("stuck" if n["status"] == "stuck" else "formalized")}'
            f'{badge(s.topic_title(n["topic"]), "dom")}</span></div>'
            + (f'<p class="prose">{e(n["informal"])}</p>' if n["informal"] else "")
            + f'<pre class="sig">{e(n["statement"])}</pre></article>'
            for n in loose
        )
        secs.append(
            '<section class="pgroup" id="open"><header class="shead"><h2>Open in the knowledge base</h2>'
            f'<span class="n">{len(loose)}</span></header>'
            '<p class="small">Statements the machine posed itself and has not proved yet. '
            f'If you can see how, say so in <a href="{e(s.discussions())}">the discussions</a>.</p>'
            f"{cards}</section>"
        )
    body = f"""
<header class="phead">
  <h1>Community problems</h1>
  <p class="lead">Statements submitted by people, attempted by the machine. A
  problem counts as proved when every declaration answering it has passed Lean
  and the round trip.</p>
  <div class="cta"><a class="btn primary" href="{e(s.new_problem())}">Submit a problem</a>
  <a class="btn" href="{root}submit/">How it works</a></div>
</header>
<div class="facts">{counts}</div>
{"".join(secs)}
"""
    return page(s, title="Community problems", root=root, active="problems/", body=body, math=True)


def render_problem(s: Site, p: dict) -> str:
    root = "../../"
    f = p["fields"]
    parts = [
        f'<nav class="crumbs"><a href="{root}problems/">Problems</a> / #{p["number"]}</nav>',
        f'<header class="phead"><h1>{e(p["title"])}</h1><div class="badges">'
        f'{status_badge(p["status"])}'
        + (badge(f["domain"], "dom") if f.get("domain") else "")
        + (badge(f["kind"], "dom") if f.get("kind") else "")
        + "</div>"
        f'<p class="small">Posed by <a href="https://github.com/{e(p["author"])}">@{e(p["author"])}</a> '
        f'on {e(day(p["created_at"]))} · <a href="{e(p["url"])}">issue #{p["number"]}</a> '
        f'({p["comments"]} comment{"s" if p["comments"] != 1 else ""})</p></header>',
        f'<h2>Statement</h2><div class="prose big math pre-wrap">{e(f.get("statement", ""))}</div>',
    ]
    if f.get("topic"):
        parts.append(f'<p class="small">Topic: {e(f["topic"])}</p>')
    if f.get("references"):
        parts.append(f'<h2>References</h2><div class="prose pre-wrap">{e(f["references"])}</div>')
    if f.get("lean"):
        parts.append(
            "<h2>Lean suggested by the submitter</h2>"
            '<p class="small">Reference only. It has not been checked, and the '
            "statement in the knowledge base is written and verified independently.</p>"
            f'<pre>{e(f["lean"])}</pre>'
        )
    answered = s.answers.get(p["number"], [])
    if answered:
        cards = []
        for n in answered:
            d = s.by_name.get(n["name"])
            if d:
                cards.append(decl_card(s, d, root))
            else:
                cards.append(
                    f'<article class="card"><div class="card-top"><code class="decl">{e(n["name"])}</code>'
                    f'<span class="badges">{status_badge("stuck" if n.get("status") == "stuck" else "formalized")}</span></div>'
                    f'<pre class="sig">{e(n["statement"])}</pre></article>'
                )
        parts.append("<h2>In the knowledge base</h2>" + "".join(cards))
    parts.append(
        f'<div class="actions"><a class="btn" href="{e(p["url"])}">Discuss on the issue</a></div>'
    )
    return page(
        s,
        title=f'#{p["number"]} {p["title"]}',
        root=root,
        active="problems/",
        body="".join(parts),
        math=True,
        description=clip(f.get("statement", ""), 180),
    )


def render_submit(s: Site) -> str:
    root = "../"
    doms = "".join(
        f'<li><strong>{e(d["title"])}</strong> &mdash; {e(clip(d["description"], 160))}</li>'
        for d in s.kb["domains"]
    )
    body = f"""
<header class="phead">
  <h1>Submit a problem</h1>
  <p class="lead">Give the machine a statement to prove. Submissions go through a
  GitHub issue, so you need a GitHub account, and the discussion of your problem
  happens there in public.</p>
  <div class="cta"><a class="btn primary" href="{e(s.new_problem())}">Open the submission form</a></div>
</header>
<section class="doc">
  <h2>What to submit</h2>
  <p>A single, precise statement from one of the domains below. The best
  candidates are results you can point to in a textbook or paper: the machine
  is very good at careful transcription and patchy at genuinely new
  mathematics. Your own conjectures are welcome; expect some of them to end up
  under <em>needs help</em>. Famous open problems are out of scope.</p>
  <ul class="doms">{doms}</ul>
  <p>Write the statement the way you would in a paper. LaTeX between
  <code>$&hellip;$</code> is rendered. If you know Lean, you may add a Lean
  statement, but you do not have to.</p>

  <h2>What happens next</h2>
  <ol class="flow">
    <li><strong>Review.</strong> A maintainer reads every submission before the
    machine spends anything on it, since every attempt costs tokens. Accepted
    problems get the <code>accepted</code> label; declined ones are closed with a
    reason. Until then a submission is only counted on this site, not shown.</li>
    <li><strong>Formalization.</strong> The machine writes its own Lean statement.
    It must type-check, pass the round trip against your English, and not reuse a
    name for something it is not. Any Lean you supplied is reference text and is
    never run as-is.</li>
    <li><strong>Proof.</strong> The prover works on it like any other node. If it
    gets stuck it splits the statement into lemmas, and the problem shows as
    <em>needs help</em>, with the exact statement it is stuck on.</li>
    <li><strong>Publication.</strong> When everything answering your problem is
    proved, it appears under <a href="{root}problems/">Problems</a> and in the
    results, with its full proof, and the issue is updated.</li>
  </ol>

  <h2>Credit</h2>
  <p>Your GitHub handle is shown on the problem as the person who posed it.
  Everything the machine produces is public and free to use; by submitting,
  you agree that your statement may be published, reformulated and built on
  by anyone.</p>

  <h2>Challenging a result</h2>
  <p>Whether a proof is correct is not up for debate: it elaborates and
  <code>#print axioms</code> is clean, or it is not on this site. Everything else
  is. If a declaration's name claims more than it proves, if a statement is
  trivial or vacuous, or if a definition is not the one the subject uses,
  <a href="{e(s.new_verdict())}">open a challenge</a>. Every declaration page
  has a button for it too.</p>

  <h2>Just want to talk?</h2>
  <p>Questions, ideas for the curriculum and results you built on top of the
  knowledge base belong in <a href="{e(s.discussions())}">the discussions</a>.</p>
</section>
"""
    return page(s, title="Submit a problem", root=root, active="submit/", body=body)


def render_404(s: Site) -> str:
    # GitHub Pages serves 404.html for every depth, so its links are absolute.
    base = s.cfg.get("base_url", "").rstrip("/") + "/"
    body = (
        '<header class="phead"><h1>Not here</h1><p class="lead">That page does not '
        "exist. A declaration that was renamed keeps no forwarding address; search "
        f'the <a href="{e(base)}results/">results</a> for it.</p></header>'
    )
    return page(s, title="Not found", root=base, active="", body=body)


# -------------------------------------------------------------------- build
def build(kb: dict, issues: list[dict], cfg: dict, out: Path) -> dict[str, int]:
    s = Site(kb, issues, cfg)
    if out.exists():
        shutil.rmtree(out)
    shutil.copytree(HERE / "static", out / "static")

    def write(rel: str, text: str) -> None:
        path = out / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    write("index.html", render_home(s))
    write("results/index.html", render_results(s))
    write("problems/index.html", render_problems(s))
    write("submit/index.html", render_submit(s))
    write("404.html", render_404(s))
    for d in s.decls:
        write(f"d/{slug(d['name'])}/index.html", render_decl(s, d))
    published = [p for p in s.problems if p["status"] not in ("pending", "declined")]
    for p in published:
        write(f"problems/{p['number']}/index.html", render_problem(s, p))
    # Pages would otherwise run Jekyll over the output and drop nothing useful,
    # but it is slower and ignores directories that start with an underscore.
    write(".nojekyll", "")
    return {"declarations": len(s.decls), "problems": len(published)}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--out", default="_site")
    ap.add_argument("--kb", default=str(HERE / "data" / "kb.json"))
    ap.add_argument("--problems", default=str(HERE / "data" / "problems.json"))
    ap.add_argument("--config", default=str(HERE / "site.json"))
    args = ap.parse_args()
    kb = json.loads(Path(args.kb).read_text(encoding="utf-8"))
    cfg = json.loads(Path(args.config).read_text(encoding="utf-8"))
    pp = Path(args.problems)
    issues = json.loads(pp.read_text(encoding="utf-8"))["issues"] if pp.is_file() else []
    n = build(kb, issues, cfg, Path(args.out))
    print(
        f"wrote {args.out}  ({n['declarations']} declaration pages, "
        f"{n['problems']} problem pages)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
