#!/usr/bin/env python3
"""Render every machine-verified declaration as a self-contained results board.

`aftd export` writes the same material as Markdown and `scripts/dag_page.py`
draws the dependency graph. This is the page you hand to someone who is not
going to read Lean line by line: what has been proved, grouped the way the
curriculum is, searchable, each declaration's proof one click away -- and, at
the end, an acknowledgement of whoever paid for the tokens that produced it.

    python3 scripts/board.py --out board.html

Funding is read from `funding.json` (copy `scripts/funding.example.json`):

    {"currency": "USD",
     "grants": [{"funder": "Ada Lovelace", "amount_usd": 120,
                 "at": "2026-09-05", "url": "", "note": "seed grant"}]}

Attribution is a drawdown, not a guess. Every API call the run made is charged,
in time order, to the oldest grant that had already arrived and still had money
in it; a call made before any grant arrived, or after every grant ran dry, is
unfunded. A declaration is credited to whoever paid for the work in the window
that ends when Lean accepted it -- so a grant's name also appears on results it
did not itself prove, because it paid for the proposing, the failed attempts
and the round-trip checks in that stretch. The page says this out loud rather
than implying a precision the accounting does not have.
"""

from __future__ import annotations

import argparse
import html
import json
import sqlite3
import sys
import time
from datetime import datetime
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from aftd.config import Config, TRUSTED_AXIOMS  # noqa: E402
from aftd.agents.interpreter import Interpretation  # noqa: E402
from aftd.kb.curriculum import DOMAIN_BY_NAME, DOMAIN_NAMES  # noqa: E402
from aftd.lean import DEFINITION_KINDS  # noqa: E402
from aftd.llm import estimate_cost  # noqa: E402
from aftd.kb import Store  # noqa: E402

e = html.escape


# ----------------------------------------------------------------- funding
def _epoch(text: str) -> float:
    """A grant date to a timestamp; an undated grant counts as always open."""
    text = (text or "").strip()
    if not text:
        return 0.0
    for fmt in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M", "%Y-%m-%d"):
        try:
            return datetime.strptime(text, fmt).timestamp()
        except ValueError:
            pass
    try:
        return datetime.fromisoformat(text).timestamp()
    except ValueError:
        return 0.0


def load_grants(path: Path) -> tuple[list[dict], str]:
    if not path.is_file():
        return [], "USD"
    data = json.loads(path.read_text(encoding="utf-8"))
    currency = data.get("currency", "USD")
    grants = []
    for i, g in enumerate(data.get("grants") or []):
        funder = (g.get("funder") or "").strip()
        amount = float(g.get("amount_usd") or g.get("amount") or 0.0)
        if not funder or amount <= 0:
            continue
        grants.append(
            {
                "id": f"g{i}",
                "funder": funder,
                "amount": amount,
                "at": _epoch(g.get("at", "")),
                "at_text": (g.get("at") or "").strip(),
                "note": (g.get("note") or "").strip(),
                "url": (g.get("url") or "").strip(),
                "remaining": amount,
                "spent": 0.0,
                "results": 0,
            }
        )
    # Oldest grant first: that is the order the drawdown consumes them in.
    grants.sort(key=lambda g: (g["at"], g["id"]))
    return grants, currency


def charge_usage(db_path: Path, grants: list[dict]) -> list[dict]:
    """Charge every API call, in time order, to the oldest open grant."""
    con = sqlite3.connect(db_path)
    con.row_factory = sqlite3.Row
    rows = con.execute(
        "SELECT ts, model, input_tokens i, output_tokens o, cache_read cr,"
        " cache_write cw FROM usage ORDER BY ts"
    ).fetchall()
    con.close()
    charges = []
    for r in rows:
        cost = estimate_cost(
            r["model"], r["i"] or 0, r["o"] or 0, r["cr"] or 0, r["cw"] or 0
        )
        left, parts = cost, []
        for g in grants:
            if left <= 1e-12:
                break
            if g["at"] > r["ts"] or g["remaining"] <= 1e-12:
                continue
            take = min(left, g["remaining"])
            g["remaining"] -= take
            g["spent"] += take
            left -= take
            parts.append((g["id"], take))
        if left > 1e-12:
            parts.append((None, left))  # nobody's grant covered this call
        charges.append({"ts": r["ts"], "cost": cost, "parts": parts})
    return charges


def attribute(nodes: list, charges: list[dict]) -> dict[str, dict]:
    """Credit each proved node to whoever paid for the work leading up to it.

    The window for a node ends the moment Lean accepted it and starts where the
    previous node's window ended, so every dollar the run spent lands on
    exactly one result -- including the dollars spent on attempts that failed.
    """
    order = sorted(nodes, key=lambda n: (n.updated_at, n.proved_seq))
    out: dict[str, dict] = {}
    i, last_gid = 0, None
    for n in order:
        acc: dict[str | None, float] = {}
        while i < len(charges) and charges[i]["ts"] <= n.updated_at:
            for gid, amt in charges[i]["parts"]:
                acc[gid] = acc.get(gid, 0.0) + amt
            if charges[i]["parts"]:
                last_gid = max(charges[i]["parts"], key=lambda p: p[1])[0]
            i += 1
        if acc:
            primary = max(acc.items(), key=lambda kv: kv[1])[0]
        else:
            # Proved inside the same breath as the node before it (a batch of
            # definitions, say): credit whoever was paying at that moment.
            primary = last_gid
        out[n.id] = {
            "primary": primary,
            "cost": round(sum(acc.values()), 4),
            "shares": {k or "": round(v, 4) for k, v in acc.items()},
        }
    return out


# ------------------------------------------------------------------ collect
SYMBOL = {"USD": "$", "EUR": "€", "GBP": "£", "CNY": "¥", "JPY": "¥"}


def money(x: float, currency: str) -> str:
    sym = SYMBOL.get(currency.upper())
    return f"{sym}{x:,.2f}" if sym else f"{x:,.2f} {currency}"


def collect(cfg: Config, funding_path: Path) -> dict:
    store = Store(cfg.db_path)
    nodes = store.proved_in_order()
    grants, currency = load_grants(funding_path)
    charges = charge_usage(cfg.db_path, grants)
    credit = attribute(nodes, charges)

    by_id = {g["id"]: g for g in grants}
    for n in nodes:
        gid = credit[n.id]["primary"]
        if gid in by_id:
            by_id[gid]["results"] += 1

    topics = {t["name"]: t for t in store.topics()}
    tree: dict[str, dict[str, list]] = {}
    for n in nodes:
        dom = (topics.get(n.topic, {}).get("domain") or "") or "(none)"
        tree.setdefault(dom, {}).setdefault(n.topic, []).append(n)
    order = [d for d in DOMAIN_NAMES if d in tree]
    order += sorted(d for d in tree if d not in DOMAIN_NAMES)

    con = sqlite3.connect(cfg.db_path)
    con.row_factory = sqlite3.Row
    tok = con.execute(
        "SELECT COALESCE(SUM(input_tokens),0) i, COALESCE(SUM(output_tokens),0) o,"
        " COALESCE(SUM(cache_read),0) cr FROM usage"
    ).fetchone()
    models = sorted({r[0] for r in con.execute("SELECT DISTINCT model FROM usage")})
    con.close()

    spend = sum(c["cost"] for c in charges)
    funded = sum(g["spent"] for g in grants)
    return {
        "store": store,
        "nodes": nodes,
        "tree": tree,
        "order": order,
        "topics": topics,
        "credit": credit,
        "grants": grants,
        "grant_by_id": by_id,
        "currency": currency,
        "spend": spend,
        "funded": funded,
        "unfunded": max(0.0, spend - funded),
        "tokens": {"input": tok["i"], "output": tok["o"], "cache_read": tok["cr"]},
        "models": models,
        "first": min((n.updated_at for n in nodes), default=0.0),
        "last": max((n.updated_at for n in nodes), default=0.0),
        "generated": time.strftime("%Y-%m-%d %H:%M"),
    }


# ------------------------------------------------------------------- render
def dom_title(name: str) -> str:
    d = DOMAIN_BY_NAME.get(name)
    return d.title if d else name


def fact(k: str, v: str, cls: str = "") -> str:
    return (
        f'<div class="fact {cls}"><span class="k">{e(k)}</span>'
        f'<span class="v">{v}</span></div>'
    )


def render_explanation(n) -> str:
    """The proof in words, each step beside the Lean lines it covers.

    Only an explanation that still matches the source is shown: one written
    for an earlier version of the proof would describe lines that are gone.
    """
    it = Interpretation.of(n)
    if it is None:
        return ""
    src = n.source().rstrip("\n").split("\n")
    steps = []
    for s in it.steps:
        code = "\n".join(src[max(0, s.start_line - 1) : s.end_line])
        lemmas = (
            '<p class="uses">uses '
            + ", ".join(f"<code>{e(x)}</code>" for x in s.lemmas)
            + "</p>"
            if s.lemmas
            else ""
        )
        auto = ' <span class="auto">automation</span>' if s.automation else ""
        steps.append(
            f"<li><p class=\"claim\">{e(s.claim)}{auto}</p>"
            f'<p class="why">{e(s.explanation)}</p>{lemmas}'
            f"<pre>{e(code)}</pre></li>"
        )
    gloss = ""
    if it.glossary:
        gloss = '<dl class="gloss">' + "".join(
            f"<dt><code>{e(k)}</code></dt><dd>{e(v)}</dd>"
            for k, v in it.glossary.items()
        ) + "</dl>"
    notes = list(it.caveats) + [f"Unresolved check: {x}" for x in it.issues]
    caveats = (
        '<ul class="caveats">' + "".join(f"<li>{e(x)}</li>" for x in notes) + "</ul>"
        if notes
        else ""
    )
    return (
        '<details class="explain"><summary>The proof, explained</summary>'
        f'<p class="prose">{e(it.summary)}</p>'
        f'<ol class="steps">{"".join(steps)}</ol>{gloss}{caveats}'
        f'<p class="disclaim">{e(it.disclaimer())}</p></details>'
    )


def render_entry(d: dict, n, seq: int) -> str:
    store, credit = d["store"], d["credit"]
    cr = credit.get(n.id, {})
    gid = cr.get("primary")
    grant = d["grant_by_id"].get(gid)
    axioms = [a.strip() for a in (n.axioms or "").split(",") if a.strip()]
    clean = axioms and all(a in TRUSTED_AXIOMS for a in axioms)
    deps = [x.name for x in store.direct_deps(n.id)]
    is_def = n.kind in DEFINITION_KINDS
    hay = " ".join([n.name, n.informal, n.topic, n.statement]).lower()

    left = [
        f'<span class="seq">#{seq}</span>',
        f'<span class="kind">{e(n.kind)}</span>',
    ]
    if clean:
        left.append(
            '<span class="ok" title="#print axioms returned only the trusted set">verified</span>'
        )
    if grant:
        left.append(
            f'<span class="grant" title="paid for out of the grant from '
            f'{e(grant["funder"])}">{e(grant["funder"])}</span>'
        )
    body = [
        f'<h4 id="n-{e(n.name)}"><a href="#n-{e(n.name)}">{e(n.name)}</a></h4>',
    ]
    if n.informal:
        body.append(f'<p class="prose">{e(n.informal.strip())}</p>')
    body.append(f'<pre class="sig">{e(n.statement.strip())}</pre>')
    explained = render_explanation(n)
    if explained:
        body.append(explained)
        left.append(
            '<span class="explained" title="the proof is explained in words below">'
            "explained</span>"
        )
    body.append(
        "<details><summary>Lean source</summary>"
        f"<pre>{e(n.source().strip())}</pre></details>"
    )
    tail = []
    if axioms:
        chips = "".join(
            f'<code class="{"ok" if a in TRUSTED_AXIOMS else "bad"}">{e(a)}</code>'
            for a in axioms
        )
        tail.append(f'<span class="ax">{chips}</span>')
    if deps:
        tail.append(
            '<span class="deps">built on '
            + ", ".join(f'<a href="#n-{e(x)}">{e(x)}</a>' for x in deps)
            + "</span>"
        )
    if tail:
        body.append(f'<div class="foot">{"".join(tail)}</div>')
    return (
        f'<article class="entry" data-kind="{"def" if is_def else "theorem"}" '
        f'data-funder="{e(gid or "")}" data-q="{e(hay)}">'
        f'<div class="meta">{"".join(left)}</div>'
        f'<div class="body">{"".join(body)}</div></article>'
    )


def render_results(d: dict) -> tuple[str, str]:
    """The declaration list, and the index rail that navigates it."""
    sections, rail = [], []
    seq = {n.id: i + 1 for i, n in enumerate(d["nodes"])}
    for dom in d["order"]:
        tps = d["tree"][dom]
        count = sum(len(v) for v in tps.values())
        meta = DOMAIN_BY_NAME.get(dom)
        head = [
            f'<header class="dhead"><h2 id="d-{e(dom)}">{e(dom_title(dom))}</h2>',
            f'<span class="n">{count}</span></header>',
        ]
        if meta:
            head.append(f'<p class="lede">{e(meta.description)}</p>')
        topics = []
        rail_topics = []
        for tname in sorted(tps, key=lambda t: -len(tps[t])):
            ns = tps[tname]
            info = d["topics"].get(tname, {})
            title = info.get("title") or tname
            target = info.get("target") or 0
            entries = "".join(render_entry(d, n, seq[n.id]) for n in ns)
            bar = ""
            if target:
                pct = min(100, round(100 * len(ns) / target))
                bar = (
                    f'<span class="bar" title="{len(ns)} of a target of {target}">'
                    f'<span style="width:{pct}%"></span></span>'
                    f'<span class="tnum">{len(ns)}/{target}</span>'
                )
            topics.append(
                f'<section class="topic" id="t-{e(tname)}">'
                f'<header class="thead"><h3>{e(title)}</h3>'
                f"<code>{e(tname)}</code>{bar}</header>{entries}</section>"
            )
            rail_topics.append(
                f'<li><a href="#t-{e(tname)}"><span class="t">{e(title)}</span>'
                f'<span class="n">{len(ns)}</span></a></li>'
            )
        sections.append(
            f'<section class="domain" data-domain="{e(dom)}">'
            f'{"".join(head)}{"".join(topics)}</section>'
        )
        rail.append(
            f'<li class="rdom"><a href="#d-{e(dom)}">'
            f'<span class="t">{e(dom_title(dom))}</span>'
            f'<span class="n">{count}</span></a>'
            f'<ul class="topics">{"".join(rail_topics)}</ul></li>'
        )
    return "".join(sections), f'<ul class="rail-list">{"".join(rail)}</ul>'


def render_ack(d: dict) -> str:
    grants = d["grants"]
    if not grants:
        return ""
    cur = d["currency"]
    rows = []
    for g in grants:
        line = [
            f'<div class="who"><span class="name">{e(g["funder"])}</span>'
            f'<span class="gave">{money(g["amount"], cur)}'
            + (f' · {e(g["at_text"])}' if g["at_text"] else "")
            + "</span></div>"
        ]
        if g["spent"] <= 0.005:
            paid = (
                f'Not drawn on yet \u2014 the full {money(g["amount"], cur)} is '
                f"waiting for the next stretch of the run"
            )
        else:
            paid = (
                f'{money(g["spent"], cur)} of API calls charged to this grant, and '
                f'{g["results"]} declaration{"s" if g["results"] != 1 else ""} '
                f"carry its name"
            )
            if g["remaining"] > 0.005:
                paid += f'; {money(g["remaining"], cur)} is still open'
        line.append(f'<p class="paid">{paid}.</p>')
        if g["note"]:
            line.append(f'<p class="note">{e(g["note"])}</p>')
        if g["url"]:
            line.append(
                f'<p class="note"><a href="{e(g["url"])}">{e(g["url"])}</a></p>'
            )
        rows.append(f'<li class="grant-row">{"".join(line)}</li>')

    given = sum(g["amount"] for g in grants)
    unfunded = ""
    if d["unfunded"] > 0.005:
        unfunded = (
            f'<p class="small">{money(d["unfunded"], cur)} of the '
            f'{money(d["spend"], cur)} spent so far fell outside any grant '
            f"&mdash; before the first one arrived, or after the last one ran dry.</p>"
        )
    return f"""
<section class="ack" id="acknowledgements">
  <h2>Acknowledgements <span class="cn">致谢</span></h2>
  <p class="ack-lede">Every declaration above cost tokens &mdash; to find, to
  state, to fail at, and finally to prove. The bill so far is
  {money(d["spend"], cur)}, and {money(d["funded"], cur)} of it was paid out of
  the {money(given, cur)} the people below put up. They funded the run without
  asking for anything back; the results are theirs as much as the loop's.</p>
  <ul class="grants">{"".join(rows)}</ul>
  {unfunded}
  <p class="small">How a name lands on a result: each API call is charged, in
  time order, to the oldest grant that had arrived and still had money in it.
  A declaration carries whoever paid for the work in the window ending when
  Lean accepted it &mdash; the proposing and the failed attempts included, not
  just the successful proof.</p>
</section>"""


def render(d: dict) -> str:
    results, rail = render_results(d)
    nodes = d["nodes"]
    defs = sum(1 for n in nodes if n.kind in DEFINITION_KINDS)
    topics = sum(len(v) for v in d["tree"].values())
    cur = d["currency"]
    facts = [
        fact("declarations", f"{len(nodes):,}", "hl"),
        fact("theorems", f"{len(nodes) - defs:,}"),
        fact("definitions", f"{defs:,}"),
        fact("topics", f"{topics}"),
        fact("domains", f"{len(d['order'])}"),
        fact("api spend", money(d["spend"], cur)),
    ]
    if d["grants"]:
        share = round(100 * d["funded"] / d["spend"]) if d["spend"] else 0
        facts.append(fact("funded", f"{share}%", "gr"))
    filters = [
        '<div class="chips" role="group" aria-label="Kind">',
        '<button class="chip on" data-filter="kind" data-value="all">All</button>',
        '<button class="chip" data-filter="kind" data-value="theorem">Theorems</button>',
        '<button class="chip" data-filter="kind" data-value="def">Definitions</button>',
        "</div>",
    ]
    if d["grants"]:
        fc = [
            '<div class="chips" role="group" aria-label="Funder">',
            '<button class="chip on" data-filter="funder" data-value="all">Any funder</button>',
        ]
        for g in d["grants"]:
            fc.append(
                f'<button class="chip gr" data-filter="funder" data-value="{e(g["id"])}">'
                f'{e(g["funder"])}</button>'
            )
        fc.append("</div>")
        filters += fc
    span = ""
    if nodes:
        span = (
            f'{time.strftime("%d %b %Y", time.localtime(d["first"]))} – '
            f'{time.strftime("%d %b %Y", time.localtime(d["last"]))}'
        )
    foot = (
        f'<div>Trusted axioms: <code>{e(" · ".join(sorted(TRUSTED_AXIOMS)))}</code>. '
        f"Anything else fails the check.</div>"
        f'<div>Models: <code>{e(", ".join(d["models"]) or "--")}</code> · '
        f'{d["tokens"]["input"]:,} input / {d["tokens"]["output"]:,} output tokens '
        f"· proved {e(span)}</div>"
        f'<div>Snapshot {e(d["generated"])} · regenerate with '
        f"<code>python3 scripts/board.py</code>"
        + ("" if d["grants"] else " · no funding recorded in <code>funding.json</code>")
        + "</div>"
    )
    return (
        TEMPLATE.replace("__FACTS__", "".join(facts))
        .replace("__FILTERS__", "".join(filters))
        .replace("__RAIL__", rail)
        .replace("__RESULTS__", results)
        .replace("__ACK__", render_ack(d))
        .replace("__FOOT__", foot)
        .replace("__TOTAL__", str(len(nodes)))
    )


TEMPLATE = """<title>AFTD Verified Results</title>
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Archivo:wght@400;500;600;700&family=JetBrains+Mono:wght@400;500;700&family=Source+Serif+4:opsz,wght@8..60,400;8..60,600&display=swap">
<style>
:root{
  --ground:#f3f3f8; --panel:#ffffff; --panel-2:#fafaff;
  --ink:#191731; --ink-2:#57546f; --ink-3:#8481a0;
  --rule:#dedce9; --rule-2:#ecebf3;
  --accent:#4437a6; --proved:#2c7a52; --grant:#8a5a10; --bad:#ab5219;
  --ui:'Archivo',system-ui,-apple-system,'Segoe UI',sans-serif;
  --mono:'JetBrains Mono',ui-monospace,'SF Mono',Menlo,monospace;
  --prose:'Source Serif 4',Georgia,'Times New Roman',serif;
}
@media (prefers-color-scheme:dark){ :root:not([data-theme="light"]){
  --ground:#121120; --panel:#1a1929; --panel-2:#201f31;
  --ink:#eae8f4; --ink-2:#a5a2bd; --ink-3:#78758f;
  --rule:#2f2d45; --rule-2:#26243a;
  --accent:#9d90ff; --proved:#5cbd85; --grant:#e0b055; --bad:#e28b50;
}}
:root[data-theme="dark"]{
  --ground:#121120; --panel:#1a1929; --panel-2:#201f31;
  --ink:#eae8f4; --ink-2:#a5a2bd; --ink-3:#78758f;
  --rule:#2f2d45; --rule-2:#26243a;
  --accent:#9d90ff; --proved:#5cbd85; --grant:#e0b055; --bad:#e28b50;
}
*{box-sizing:border-box}
body{margin:0;background:var(--ground);color:var(--ink);font-family:var(--ui);
     font-size:14px;line-height:1.5;-webkit-font-smoothing:antialiased}
a{color:var(--accent)}
.wrap{max-width:1180px;margin:0 auto;padding-block:28px 48px;padding-inline:20px;
      display:flex;flex-direction:column;gap:22px}

header.page{display:flex;flex-direction:column;gap:9px}
h1{margin:0;font-size:30px;font-weight:700;letter-spacing:-.022em;text-wrap:balance}
.sub{margin:0;color:var(--ink-2);max-width:64ch}
.sub code{font-family:var(--mono);font-size:.86em;color:var(--ink)}

.facts{display:flex;flex-wrap:wrap;gap:9px}
.fact{background:var(--panel);border:1px solid var(--rule);border-radius:7px;
      padding:9px 13px;display:flex;flex-direction:column;gap:1px;min-width:92px}
.fact .k{font-size:10px;text-transform:uppercase;letter-spacing:.09em;
         color:var(--ink-3);font-weight:600}
.fact .v{font-size:19px;font-weight:600;font-variant-numeric:tabular-nums}
.fact.hl{border-color:var(--accent)} .fact.hl .v{color:var(--accent)}
.fact.gr{border-color:var(--grant)} .fact.gr .v{color:var(--grant)}

.toolbar{position:sticky;top:env(safe-area-inset-top,0px);z-index:5;
         background:var(--ground);border-bottom:1px solid var(--rule);
         padding-block:10px;display:flex;flex-wrap:wrap;gap:10px;align-items:center}
.vh{position:absolute;width:1px;height:1px;overflow:hidden;clip:rect(0 0 0 0)}
#q{flex:1 1 230px;min-width:0;font:inherit;color:var(--ink);background:var(--panel);
   border:1px solid var(--rule);border-radius:7px;padding:7px 11px}
#q:focus-visible{outline:2px solid var(--accent);outline-offset:1px}
.chips{display:flex;flex-wrap:wrap;gap:5px}
.chip{font:inherit;font-size:12px;font-weight:500;color:var(--ink-2);cursor:pointer;
      background:var(--panel);border:1px solid var(--rule);border-radius:999px;
      padding:5px 11px}
.chip:hover{color:var(--ink)}
.chip.on{background:var(--accent);border-color:var(--accent);color:#fff}
.chip.gr.on{background:var(--grant);border-color:var(--grant)}
.chip:focus-visible{outline:2px solid var(--accent);outline-offset:2px}
#count{margin-left:auto;font-size:12px;color:var(--ink-3);
       font-variant-numeric:tabular-nums}

.main{display:grid;grid-template-columns:212px minmax(0,1fr);gap:26px;align-items:start}
.rail{position:sticky;top:76px;max-height:calc(100vh - 100px);overflow:auto}
.rail-list,.rail ul{list-style:none;margin:0;padding:0}
.rail-list>li{padding-block:6px;border-top:1px solid var(--rule-2)}
.rail-list>li:first-child{border-top:0}
.rail a{text-decoration:none;color:var(--ink-2);display:flex;align-items:baseline;
        justify-content:space-between;gap:8px}
.rail a:hover{color:var(--accent)}
.rail a .t{min-width:0}
.rail a .n{flex:none;font-size:11px;color:var(--ink-3);font-variant-numeric:tabular-nums}
.rdom>a{color:var(--ink);font-weight:600;font-size:13px}
.rail .topics{margin-top:4px;display:flex;flex-direction:column;gap:3px}
.rail .topics a{font-size:12px}
.rail .topics a.here{color:var(--accent);font-weight:600}

.results{display:flex;flex-direction:column;gap:34px;min-width:0}
.domain{scroll-margin-top:84px}
.dhead{display:flex;align-items:baseline;gap:10px;border-bottom:2px solid var(--ink);
       padding-bottom:6px}
.dhead h2{margin:0;font-size:21px;font-weight:700;letter-spacing:-.015em}
.dhead .n{font-size:12px;color:var(--ink-3);font-variant-numeric:tabular-nums}
.lede{margin:9px 0 0;color:var(--ink-2);font-family:var(--prose);font-size:15px;
      max-width:68ch}
.topic{scroll-margin-top:84px;margin-top:24px}
.thead{display:flex;flex-wrap:wrap;align-items:center;gap:9px}
.thead h3{margin:0;font-size:15px;font-weight:600}
.thead code{font-family:var(--mono);font-size:11px;color:var(--ink-3)}
.bar{flex:0 0 74px;height:4px;border-radius:2px;background:var(--rule);overflow:hidden}
.bar span{display:block;height:100%;background:var(--proved)}
.tnum{font-size:11px;color:var(--ink-3);font-variant-numeric:tabular-nums}

.entry{display:grid;grid-template-columns:132px minmax(0,1fr);gap:4px 20px;
       padding-block:15px;border-top:1px solid var(--rule-2)}
.entry .meta{display:flex;flex-direction:column;gap:4px;align-items:flex-start;
             padding-top:2px}
.entry .meta span{font-size:10px;text-transform:uppercase;letter-spacing:.08em;
                  font-weight:600;color:var(--ink-3)}
.entry .seq{font-family:var(--mono);letter-spacing:0;font-variant-numeric:tabular-nums}
.entry .ok{color:var(--proved)}
.entry .meta .grant{color:var(--grant);text-transform:none;letter-spacing:.01em;
                    font-size:11.5px;font-weight:600;border-left:2px solid var(--grant);
                    padding-left:6px;line-height:1.35}
.entry .body{display:flex;flex-direction:column;gap:8px;min-width:0}
.entry h4{margin:0;font-family:var(--mono);font-size:13.5px;font-weight:600;
          line-height:1.35;word-break:break-word}
.entry h4 a{color:var(--ink);text-decoration:none}
.entry h4 a:hover{color:var(--accent)}
.prose{margin:0;font-family:var(--prose);font-size:15px;line-height:1.55;
       max-width:68ch;color:var(--ink)}
pre{margin:0;font-family:var(--mono);font-size:11.5px;line-height:1.55;
    background:var(--panel-2);border:1px solid var(--rule-2);border-radius:6px;
    padding:9px 10px;overflow-x:auto;white-space:pre-wrap;word-break:break-word;
    color:var(--ink)}
pre.sig{background:var(--panel);border-color:var(--rule);border-left:3px solid var(--proved)}
details summary{cursor:pointer;font-size:11.5px;color:var(--ink-3);
                text-transform:uppercase;letter-spacing:.07em;font-weight:600;
                list-style:none;width:max-content}
details summary::-webkit-details-marker{display:none}
details summary::before{content:"\\25b8 ";display:inline-block;transition:transform .12s}
details[open] summary::before{content:"\\25be "}
details summary:hover{color:var(--accent)}
details>pre{margin-top:7px}
.explain[open]{display:flex;flex-direction:column;gap:10px}
.explain>.prose{margin-top:7px}
.steps{margin:0;padding-left:22px;display:flex;flex-direction:column;gap:12px}
.steps li{padding-left:2px}
.steps .claim{margin:0;font-family:var(--prose);font-size:15px;font-weight:600;
              line-height:1.45;max-width:68ch}
.steps .why{margin:3px 0 6px;font-family:var(--prose);font-size:14.5px;
            line-height:1.55;max-width:68ch;color:var(--ink-2)}
.steps .uses{margin:0 0 6px;font-size:11.5px;color:var(--ink-3)}
.steps code,.gloss code{font-family:var(--mono);font-size:11px}
.steps .auto{font-size:10px;text-transform:uppercase;letter-spacing:.07em;
             font-weight:600;color:var(--ink-3);margin-left:6px}
.gloss{margin:0;display:grid;grid-template-columns:max-content minmax(0,1fr);
       gap:4px 12px;font-size:13px;line-height:1.5}
.gloss dt{color:var(--ink-2);word-break:break-word}
.gloss dd{margin:0;font-family:var(--prose);color:var(--ink)}
@media (max-width:640px){.gloss{grid-template-columns:minmax(0,1fr)}
  .gloss dd{margin-bottom:6px}}
.caveats{margin:0;padding-left:18px;font-size:13px;line-height:1.5;color:var(--ink-2)}
.disclaim{margin:0;font-size:11.5px;font-style:italic;color:var(--ink-3);max-width:72ch}
.entry .meta .explained{color:var(--accent)}
.foot{display:flex;flex-wrap:wrap;gap:6px 14px;align-items:center;font-size:11.5px;
      color:var(--ink-3)}
.ax{display:flex;flex-wrap:wrap;gap:4px}
.ax code{font-family:var(--mono);font-size:10.5px;padding:2px 7px;border-radius:999px;
         border:1px solid var(--rule);color:var(--ink-2)}
.ax code.ok{color:var(--proved);border-color:var(--proved)}
.ax code.bad{color:var(--bad);border-color:var(--bad)}
.deps a{font-family:var(--mono);font-size:11px;color:var(--ink-2);text-decoration:none;
        border-bottom:1px dotted var(--rule)}
.deps a:hover{color:var(--accent)}

.ack{border-top:2px solid var(--grant);padding-top:18px;
     display:flex;flex-direction:column;gap:12px}
.ack h2{margin:0;font-family:var(--prose);font-size:24px;font-weight:600;
        letter-spacing:-.01em}
.ack h2 .cn{color:var(--grant);font-size:19px;margin-left:6px}
.ack-lede{margin:0;font-family:var(--prose);font-size:16px;line-height:1.6;
          max-width:66ch;color:var(--ink)}
.grants{list-style:none;margin:0;padding:0;display:flex;flex-direction:column;gap:2px}
.grant-row{background:var(--panel);border:1px solid var(--rule);border-left:3px solid var(--grant);
           border-radius:7px;padding:12px 14px;display:flex;flex-direction:column;gap:4px}
.grant-row .who{display:flex;flex-wrap:wrap;align-items:baseline;gap:10px}
.grant-row .name{font-family:var(--prose);font-size:18px;font-weight:600}
.grant-row .gave{font-size:12px;font-weight:600;color:var(--grant);
                 font-variant-numeric:tabular-nums}
.grant-row .paid{margin:0;font-size:13px;color:var(--ink-2)}
.grant-row .note{margin:0;font-family:var(--prose);font-size:14px;color:var(--ink-2)}
.small{margin:0;font-size:12px;color:var(--ink-3);max-width:74ch}

footer{border-top:1px solid var(--rule);padding-top:14px;color:var(--ink-3);
       font-size:12px;display:flex;flex-direction:column;gap:5px}
footer code{font-family:var(--mono);color:var(--ink-2)}
.hidden{display:none!important}
@media (max-width:860px){
  .main{grid-template-columns:minmax(0,1fr)}
  .rail{position:static;max-height:none}
  .rail .topics{display:none}
  .rail-list{display:flex;flex-wrap:wrap;gap:6px}
  .rail-list>li{border-top:0;padding:0}
  .rdom{background:var(--panel);border:1px solid var(--rule);border-radius:999px;
        padding:5px 11px}
  .entry{grid-template-columns:minmax(0,1fr);gap:8px}
  .entry .meta{flex-direction:row;flex-wrap:wrap;align-items:center;gap:8px}
  .entry .meta .grant{border-left:0;padding-left:0}
}
@media (prefers-reduced-motion:reduce){*{transition:none!important}}
</style>

<div class="wrap">
<header class="page">
  <h1>AFTD Verified Results</h1>
  <p class="sub">Everything three agents have gotten past Lean&nbsp;4 and Mathlib.
  A declaration appears here only when Lean elaborated it and
  <code>#print axioms</code> came back with nothing outside the trusted set
  &mdash; which is what rules out <code>sorry</code> (<code>sorryAx</code>),
  <code>native_decide</code> (<code>Lean.ofReduceBool</code>) and any axiom an
  agent declared for itself. Within a topic they are listed in the order they
  were proved, so a declaration's dependencies always come before it.</p>
</header>

<div class="facts">__FACTS__</div>

<div class="toolbar">
  <label class="vh" for="q">Search declarations</label>
  <input id="q" type="search" placeholder="Search names and statements" autocomplete="off">
  __FILTERS__
  <span id="count"></span>
</div>

<div class="main">
  <nav class="rail" aria-label="Contents">__RAIL__</nav>
  <div class="results" id="results">__RESULTS__</div>
</div>

__ACK__

<footer>__FOOT__</footer>
</div>

<script>
const TOTAL = __TOTAL__;
const results = document.getElementById('results');
const entries = [...results.querySelectorAll('.entry')];
const topics = [...results.querySelectorAll('.topic')];
const domains = [...results.querySelectorAll('.domain')];
const count = document.getElementById('count');
const state = {q: '', kind: 'all', funder: 'all'};

function apply() {
  const q = state.q.trim().toLowerCase();
  let shown = 0;
  for (const el of entries) {
    const ok = (!q || el.dataset.q.includes(q))
      && (state.kind === 'all' || el.dataset.kind === state.kind)
      && (state.funder === 'all' || el.dataset.funder === state.funder);
    el.classList.toggle('hidden', !ok);
    if (ok) shown++;
  }
  for (const t of topics)
    t.classList.toggle('hidden', !t.querySelector('.entry:not(.hidden)'));
  for (const d of domains)
    d.classList.toggle('hidden', !d.querySelector('.entry:not(.hidden)'));
  count.textContent = shown === TOTAL
    ? `${TOTAL} declarations`
    : `${shown} of ${TOTAL} declarations`;
}

document.getElementById('q').addEventListener('input', ev => {
  state.q = ev.target.value; apply();
});
for (const chip of document.querySelectorAll('.chip[data-filter]')) {
  chip.addEventListener('click', () => {
    const group = chip.dataset.filter;
    state[group] = chip.dataset.value;
    document.querySelectorAll(`.chip[data-filter="${group}"]`)
      .forEach(c => c.classList.toggle('on', c === chip));
    apply();
  });
}
apply();

// Rail follows the reader: whichever topic heading last crossed the toolbar.
const links = new Map([...document.querySelectorAll('.rail .topics a')]
  .map(a => [a.getAttribute('href').slice(1), a]));
const spy = new IntersectionObserver(es => {
  for (const en of es) {
    if (!en.isIntersecting) continue;
    links.forEach(a => a.classList.remove('here'));
    links.get(en.target.id)?.classList.add('here');
    break;
  }
}, {rootMargin: '-80px 0px -70% 0px'});
topics.forEach(t => spy.observe(t));
</script>
"""


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--out", default=str(ROOT / "board.html"))
    ap.add_argument("--config", default=None)
    ap.add_argument("--funding", default=str(ROOT / "funding.json"))
    args = ap.parse_args()
    d = collect(Config.load(args.config), Path(args.funding))
    Path(args.out).write_text(render(d), encoding="utf-8")
    note = (
        f"{len(d['grants'])} grant(s) acknowledged"
        if d["grants"]
        else f"no grants in {args.funding} -- acknowledgements omitted"
    )
    print(
        f"wrote {args.out}  ({len(d['nodes'])} declarations, "
        f"{len(d['order'])} domain(s), {note})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
