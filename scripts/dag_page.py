#!/usr/bin/env python3
"""Render the knowledge-base DAG as a self-contained HTML page.

`aftd graph` emits Graphviz, which needs `dot` installed and gives a static
picture. This gives the same graph as something you can actually interrogate:
click a node and read the Lean statement, the proof and the axioms it was
accepted under. Regenerate any time -- it reads the live SQLite database.

    python3 scripts/dag_page.py --out dag.html
"""

from __future__ import annotations

import argparse
import html
import json
import sqlite3
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from aftd.config import Config, TRUSTED_AXIOMS  # noqa: E402
from aftd.llm import estimate_cost  # noqa: E402

STATUS_ORDER = ["proved", "proving", "stated", "stuck", "rejected", "proposed"]


def collect(cfg: Config) -> dict:
    con = sqlite3.connect(cfg.db_path)
    con.row_factory = sqlite3.Row
    nodes = [dict(r) for r in con.execute("SELECT * FROM nodes")]
    edges = [dict(r) for r in con.execute("SELECT src, dst, kind FROM edges")]
    usage = [
        dict(r)
        for r in con.execute(
            "SELECT model, SUM(input_tokens) i, SUM(output_tokens) o, "
            "SUM(cache_read) cr, SUM(cache_write) cw FROM usage GROUP BY model"
        )
    ]
    cost = sum(
        estimate_cost(u["model"], u["i"] or 0, u["o"] or 0, u["cr"] or 0, u["cw"] or 0)
        for u in usage
    )
    for n in nodes:
        n["axioms"] = [
            a.strip() for a in (n.get("axioms") or "").split(",") if a.strip()
        ]
        try:
            n["meta"] = json.loads(n.get("meta") or "{}")
        except json.JSONDecodeError:
            n["meta"] = {}
        for k in ("imports", "doc", "last_error"):
            n[k] = n.get(k) or ""
    return {
        "nodes": nodes,
        "edges": edges,
        "cost": round(cost, 4),
        "tokens": {
            "input": sum(u["i"] or 0 for u in usage),
            "output": sum(u["o"] or 0 for u in usage),
            "cache_read": sum(u["cr"] or 0 for u in usage),
        },
        "models": sorted({u["model"] for u in usage}),
        "trusted": sorted(TRUSTED_AXIOMS),
        "generated": time.strftime("%Y-%m-%d %H:%M"),
    }


TEMPLATE = """<title>AFTD Dependency Graph</title>
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Archivo:wght@400;500;600;700&family=JetBrains+Mono:wght@400;500;700&family=Source+Serif+4:opsz,wght@8..60,400;8..60,600&display=swap">
<style>
:root {
  --ground:#f3f3f8; --panel:#ffffff; --panel-2:#fafaff;
  --ink:#191731; --ink-2:#57546f; --ink-3:#8481a0;
  --rule:#dedce9; --rule-2:#ecebf3;
  --accent:#4437a6;
  --proved:#2c7a52; --proving:#9d7016; --stated:#5c5980;
  --stuck:#ab5219; --rejected:#95495a; --proposed:#6f6c8e;
  --node-w:236px; --node-h:68px;
  --ui:'Archivo',system-ui,-apple-system,'Segoe UI',sans-serif;
  --mono:'JetBrains Mono',ui-monospace,'SF Mono',Menlo,monospace;
  --prose:'Source Serif 4',Georgia,'Times New Roman',serif;
}
@media (prefers-color-scheme:dark){ :root:not([data-theme="light"]){
  --ground:#121120; --panel:#1a1929; --panel-2:#201f31;
  --ink:#eae8f4; --ink-2:#a5a2bd; --ink-3:#78758f;
  --rule:#2f2d45; --rule-2:#26243a;
  --accent:#9d90ff;
  --proved:#5cbd85; --proving:#dfa63f; --stated:#a5a2bd;
  --stuck:#e28b50; --rejected:#d5808f; --proposed:#8f8cae;
}}
:root[data-theme="dark"]{
  --ground:#121120; --panel:#1a1929; --panel-2:#201f31;
  --ink:#eae8f4; --ink-2:#a5a2bd; --ink-3:#78758f;
  --rule:#2f2d45; --rule-2:#26243a;
  --accent:#9d90ff;
  --proved:#5cbd85; --proving:#dfa63f; --stated:#a5a2bd;
  --stuck:#e28b50; --rejected:#d5808f; --proposed:#8f8cae;
}
*{box-sizing:border-box}
body{margin:0;background:var(--ground);color:var(--ink);font-family:var(--ui);
     font-size:14px;line-height:1.5;-webkit-font-smoothing:antialiased}
.wrap{max-width:1400px;margin:0 auto;padding:28px 24px 40px;
      display:flex;flex-direction:column;gap:20px}

header{display:flex;flex-direction:column;gap:8px}
h1{margin:0;font-size:26px;font-weight:700;letter-spacing:-.02em;text-wrap:balance}
.sub{margin:0;color:var(--ink-2);max-width:66ch}
.sub code{font-family:var(--mono);font-size:.86em;color:var(--ink)}

.facts{display:flex;flex-wrap:wrap;gap:10px}
.fact{background:var(--panel);border:1px solid var(--rule);border-radius:7px;
      padding:9px 13px;display:flex;flex-direction:column;gap:1px;min-width:96px}
.fact .k{font-size:10px;text-transform:uppercase;letter-spacing:.09em;color:var(--ink-3);font-weight:600}
.fact .v{font-size:18px;font-weight:600;font-variant-numeric:tabular-nums}
.fact .v.mono{font-family:var(--mono);font-size:13px;font-weight:500}
.fact.hl{border-color:var(--accent)}
.fact.hl .v{color:var(--accent)}

.status-strip{display:flex;flex-wrap:wrap;gap:6px;align-items:center}
.chip{display:inline-flex;align-items:center;gap:6px;padding:4px 10px;border-radius:999px;
      border:1px solid var(--rule);background:var(--panel);font-size:12px;font-weight:500}
.chip .dot{width:8px;height:8px;border-radius:50%;background:currentColor;flex:none}
.chip .n{font-variant-numeric:tabular-nums;font-weight:700}
.chip .lbl{color:var(--ink-2)}
.s-proved{color:var(--proved)} .s-proving{color:var(--proving)}
.s-stated{color:var(--stated)} .s-stuck{color:var(--stuck)}
.s-rejected{color:var(--rejected)} .s-proposed{color:var(--proposed)}

.main{display:grid;grid-template-columns:minmax(0,1fr) 372px;gap:18px;align-items:start}
@media (max-width:1040px){ .main{grid-template-columns:minmax(0,1fr)} }

.graphbox{background:var(--panel);border:1px solid var(--rule);border-radius:10px;overflow:hidden}
.graphbar{display:flex;flex-wrap:wrap;gap:14px;align-items:center;justify-content:space-between;
          padding:10px 14px;border-bottom:1px solid var(--rule-2);background:var(--panel-2)}
.legend{display:flex;flex-wrap:wrap;gap:14px;align-items:center;font-size:11.5px;color:var(--ink-2)}
.legend .key{display:inline-flex;align-items:center;gap:6px}
.legend svg{display:block;color:var(--ink-3)}
.hint{font-size:11.5px;color:var(--ink-3)}
.canvas{position:relative;overflow:auto;padding:26px;min-height:340px}
.stage{position:relative}
.edges{position:absolute;inset:0;pointer-events:none;overflow:visible;color:var(--ink-3)}

.node{position:absolute;width:var(--node-w);height:var(--node-h);text-align:left;
      background:var(--panel);border:1px solid var(--rule);border-left:3px solid currentColor;
      border-radius:7px;padding:8px 10px;cursor:pointer;font:inherit;color:var(--stated);
      display:flex;flex-direction:column;gap:3px;overflow:hidden;
      transition:opacity .15s,border-color .15s,box-shadow .15s}
.node:focus-visible{outline:2px solid var(--accent);outline-offset:2px}
.node .nm{font-family:var(--mono);font-size:11.5px;font-weight:500;color:var(--ink);
          line-height:1.32;word-break:break-word;
          display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;overflow:hidden}
.node .meta{font-size:10px;text-transform:uppercase;letter-spacing:.07em;
            color:currentColor;font-weight:600;margin-top:auto}
.node.sel{box-shadow:0 0 0 2px var(--accent);border-color:var(--accent)}
.stage.focused .node{opacity:.24}
.stage.focused .node.lit{opacity:1}
.edges path{transition:opacity .15s}
.stage.focused .edges path{opacity:.12}
.stage.focused .edges path.lit{opacity:1}

.inspect{background:var(--panel);border:1px solid var(--rule);border-radius:10px;
         padding:16px;position:sticky;top:18px;display:flex;flex-direction:column;gap:12px}
.inspect h2{margin:0;font-family:var(--mono);font-size:14px;font-weight:700;
            word-break:break-word;line-height:1.35}
.tagrow{display:flex;flex-wrap:wrap;gap:6px}
.tag{font-size:10.5px;text-transform:uppercase;letter-spacing:.07em;font-weight:600;
     border:1px solid var(--rule);border-radius:5px;padding:3px 7px;color:var(--ink-2)}
.tag.status{color:currentColor;border-color:currentColor}
.field{display:flex;flex-direction:column;gap:5px}
.field .k{font-size:10px;text-transform:uppercase;letter-spacing:.09em;
          color:var(--ink-3);font-weight:600}
.prose{font-family:var(--prose);font-size:14.5px;line-height:1.55;color:var(--ink)}
pre{margin:0;font-family:var(--mono);font-size:11.5px;line-height:1.55;
    background:var(--panel-2);border:1px solid var(--rule-2);border-radius:6px;
    padding:9px 10px;overflow-x:auto;white-space:pre-wrap;word-break:break-word;color:var(--ink)}
pre.err{color:var(--stuck)}
.ax{display:flex;flex-wrap:wrap;gap:5px}
.ax code{font-family:var(--mono);font-size:11px;padding:2px 7px;border-radius:999px;
         border:1px solid var(--rule);color:var(--ink-2)}
.ax code.ok{color:var(--proved);border-color:var(--proved)}
.verdict{font-size:11.5px;color:var(--ink-2)}
.verdict b{color:var(--proved)}

footer{border-top:1px solid var(--rule);padding-top:14px;color:var(--ink-3);font-size:12px;
       display:flex;flex-direction:column;gap:5px}
footer code{font-family:var(--mono);color:var(--ink-2)}
@media (prefers-reduced-motion:reduce){*{transition:none!important}}
</style>

<div class="wrap">
<header>
  <h1>AFTD Dependency Graph</h1>
  <p class="sub">Every node is one Lean&nbsp;4 declaration. A node reaches
  <b>proved</b> only when Lean elaborates it and <code>#print axioms</code> returns
  nothing outside the trusted set &mdash; which is what rules out <code>sorry</code>
  (<code>sorryAx</code>), <code>native_decide</code> (<code>Lean.ofReduceBool</code>)
  and any axiom the agent declared for itself.</p>
</header>

<div class="facts" id="facts"></div>
<div class="status-strip" id="strip"></div>

<div class="main">
  <div class="graphbox">
    <div class="graphbar">
      <div class="legend">
        <span class="key"><svg width="34" height="9" viewBox="0 0 34 9" aria-hidden="true"><path d="M1 4.5H26" stroke="currentColor" stroke-width="1.5" fill="none"/><polygon points="26,1.5 32,4.5 26,7.5" fill="currentColor"/></svg> depends on</span>
        <span class="key"><svg width="34" height="9" viewBox="0 0 34 9" aria-hidden="true"><path d="M1 4.5H26" stroke="currentColor" stroke-width="1.5" stroke-dasharray="4 3" fill="none"/><polygon points="26,1.5 32,4.5 26,7.5" fill="currentColor"/></svg> lemma of &mdash; a Manager decomposition</span>
      </div>
      <span class="hint">Click a node to read its Lean source. Flow is left&nbsp;&rarr;&nbsp;right: dependencies before dependents.</span>
    </div>
    <div class="canvas"><div class="stage" id="stage">
      <svg class="edges" id="edges" aria-hidden="true"></svg>
    </div></div>
  </div>
  <aside class="inspect" id="inspect"></aside>
</div>

<footer>
  <div>Trusted axioms: <code id="trusted"></code>. Anything else fails the check.</div>
  <div id="gen"></div>
</footer>
</div>

<script type="application/json" id="data">__DATA__</script>
<script>
const D = JSON.parse(document.getElementById('data').textContent);
const NODES = D.nodes, EDGES = D.edges.filter(e => e.src !== e.dst);
const byId = new Map(NODES.map(n => [n.id, n]));
const LIVE = EDGES.filter(e => byId.has(e.src) && byId.has(e.dst));
const out = new Map(), inc = new Map();
for (const n of NODES) { out.set(n.id, []); inc.set(n.id, []); }
for (const e of LIVE) { out.get(e.src).push(e); inc.get(e.dst).push(e); }

const NW = 236, NH = 68, CGAP = 96, RGAP = 20;
const fmt = n => n.toLocaleString('en-US');

// ---- facts + status counts ------------------------------------------------
const counts = {};
for (const n of NODES) counts[n.status] = (counts[n.status] || 0) + 1;
const ORDER = ['proved','proving','stated','stuck','rejected','proposed'];
document.getElementById('strip').innerHTML = ORDER.filter(s => counts[s]).map(s =>
  `<span class="chip s-${s}"><span class="dot"></span><span class="n">${counts[s]}</span>` +
  `<span class="lbl">${s}</span></span>`).join('');
document.getElementById('facts').innerHTML = [
  ['nodes', NODES.length, ''],
  ['edges', LIVE.length, ''],
  ['proved', counts.proved || 0, 'hl'],
  ['run cost', '$' + D.cost.toFixed(2), ''],
  ['tokens in / out', fmt(D.tokens.input) + ' / ' + fmt(D.tokens.output), ''],
  ['model', D.models.join(', ') || '--', 'mono'],
].map(([k, v, cls]) =>
  `<div class="fact ${cls === 'hl' ? 'hl' : ''}"><span class="k">${k}</span>` +
  `<span class="v ${cls === 'mono' ? 'mono' : ''}">${v}</span></div>`).join('');
document.getElementById('trusted').textContent = D.trusted.join(' \u00b7 ');
document.getElementById('gen').textContent =
  'Snapshot ' + D.generated + ' \u00b7 regenerate with python3 scripts/dag_page.py';

// ---- layered layout -------------------------------------------------------
const layer = new Map(NODES.map(n => [n.id, 0]));
const indeg = new Map(NODES.map(n => [n.id, inc.get(n.id).length]));
const queue = NODES.filter(n => indeg.get(n.id) === 0).map(n => n.id);
while (queue.length) {
  const id = queue.shift();
  for (const e of out.get(id)) {
    layer.set(e.dst, Math.max(layer.get(e.dst), layer.get(id) + 1));
    indeg.set(e.dst, indeg.get(e.dst) - 1);
    if (indeg.get(e.dst) === 0) queue.push(e.dst);
  }
}
const cols = [];
for (const n of NODES) (cols[layer.get(n.id)] ||= []).push(n);
for (const c of cols) c.sort((a, b) =>
  ORDER.indexOf(a.status) - ORDER.indexOf(b.status) || a.name.localeCompare(b.name));
// One barycentre pass: pull each node toward the average row of its predecessors.
const row = new Map();
cols.forEach(c => c.forEach((n, i) => row.set(n.id, i)));
cols.forEach((c, li) => {
  if (!li) return;
  const bc = n => { const p = inc.get(n.id); return p.length
    ? p.reduce((s, e) => s + row.get(e.src), 0) / p.length : row.get(n.id); };
  c.sort((a, b) => bc(a) - bc(b) || a.name.localeCompare(b.name));
  c.forEach((n, i) => row.set(n.id, i));
});
const tallest = Math.max(...cols.map(c => c.length));
const pos = new Map();
cols.forEach((c, li) => {
  const offset = (tallest - c.length) * (NH + RGAP) / 2;
  c.forEach((n, i) => pos.set(n.id, {
    x: li * (NW + CGAP), y: offset + i * (NH + RGAP) }));
});
const W = cols.length * NW + (cols.length - 1) * CGAP;
const H = tallest * NH + (tallest - 1) * RGAP;

// ---- render ---------------------------------------------------------------
const stage = document.getElementById('stage');
const svg = document.getElementById('edges');
stage.style.width = W + 'px';
stage.style.height = H + 'px';
svg.setAttribute('viewBox', `0 0 ${W} ${H}`);
svg.setAttribute('width', W);
svg.setAttribute('height', H);
svg.innerHTML =
  '<defs><marker id="ah" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="7" ' +
  'markerHeight="7" orient="auto-start-reverse">' +
  '<path d="M0 0 L8 4 L0 8 z" fill="currentColor"/></marker></defs>' +
  LIVE.map((e, i) => {
    const a = pos.get(e.src), b = pos.get(e.dst);
    const x1 = a.x + NW, y1 = a.y + NH / 2, x2 = b.x - 7, y2 = b.y + NH / 2;
    const dx = Math.max(36, (x2 - x1) * 0.55);
    return `<path d="M${x1} ${y1} C${x1 + dx} ${y1} ${x2 - dx} ${y2} ${x2} ${y2}" ` +
      `fill="none" stroke="currentColor" stroke-width="1.5" marker-end="url(#ah)" ` +
      `data-e="${i}"${e.kind === 'lemma_of' ? ' stroke-dasharray="5 4"' : ''}/>`;
  }).join('');

for (const n of NODES) {
  const p = pos.get(n.id);
  const b = document.createElement('button');
  b.className = 'node s-' + n.status;
  b.style.left = p.x + 'px';
  b.style.top = p.y + 'px';
  b.dataset.id = n.id;
  b.innerHTML = `<span class="nm"></span><span class="meta">${n.kind} \u00b7 ${n.status}</span>`;
  b.querySelector('.nm').textContent = n.name;
  b.addEventListener('click', () => select(n.id));
  stage.appendChild(b);
}

// ---- selection + connected-component highlight ----------------------------
function related(id) {
  const keep = new Set([id]), edges = new Set();
  const walk = (start, map, other) => {
    const q = [start];
    while (q.length) { const cur = q.pop();
      for (const e of map.get(cur)) {
        edges.add(LIVE.indexOf(e));
        const nxt = other(e);
        if (!keep.has(nxt)) { keep.add(nxt); q.push(nxt); } } }
  };
  walk(id, inc, e => e.src);
  walk(id, out, e => e.dst);
  return { keep, edges };
}

function select(id) {
  const n = byId.get(id);
  const { keep, edges } = related(id);
  stage.classList.add('focused');
  stage.querySelectorAll('.node').forEach(el => {
    el.classList.toggle('lit', keep.has(el.dataset.id));
    el.classList.toggle('sel', el.dataset.id === id);
  });
  svg.querySelectorAll('path').forEach(p =>
    p.classList.toggle('lit', edges.has(+p.dataset.e)));

  const deps = inc.get(id).map(e => byId.get(e.src).name);
  const users = out.get(id).map(e => byId.get(e.dst).name);
  const trusted = new Set(D.trusted);
  const parts = [];
  parts.push(`<h2>${esc(n.name)}</h2>`);
  parts.push(`<div class="tagrow"><span class="tag status s-${n.status}">${n.status}</span>` +
    `<span class="tag">${esc(n.kind)}</span><span class="tag">${esc(n.topic)}</span>` +
    `<span class="tag">depth ${n.depth}</span>` +
    `<span class="tag">interest ${n.interest}</span>` +
    (n.attempts ? `<span class="tag">${n.attempts} attempt${n.attempts > 1 ? 's' : ''}</span>` : '') +
    `</div>`);
  if (n.informal) parts.push(field('informal statement',
    `<p class="prose" style="margin:0">${esc(n.informal)}</p>`));
  parts.push(field('lean statement', `<pre>${esc(n.statement)}</pre>`));
  if (n.proof) parts.push(field(n.kind === 'theorem' ? 'proof' : 'body',
    `<pre>${esc(n.proof)}</pre>`));
  if (n.axioms.length) {
    const ok = n.axioms.every(a => trusted.has(a));
    parts.push(field('#print axioms',
      `<div class="ax">${n.axioms.map(a =>
        `<code class="${trusted.has(a) ? 'ok' : ''}">${esc(a)}</code>`).join('')}</div>` +
      `<div class="verdict">${ok ? '<b>All trusted.</b> No <code>sorryAx</code>, ' +
        'no <code>Lean.ofReduceBool</code>, no agent-declared axiom.'
        : 'Contains an untrusted axiom.'}</div>`));
  }
  if (deps.length) parts.push(field('depends on', `<pre>${esc(deps.join('\\n'))}</pre>`));
  if (users.length) parts.push(field('used by', `<pre>${esc(users.join('\\n'))}</pre>`));
  if (n.meta && n.meta.plan) parts.push(field('proof plan from the proposer',
    `<p class="prose" style="margin:0">${esc(n.meta.plan)}</p>`));
  if (n.last_error) parts.push(field('last error',
    `<pre class="err">${esc(n.last_error.slice(0, 900))}</pre>`));
  document.getElementById('inspect').innerHTML = parts.join('');
}

function field(k, body) {
  return `<div class="field"><span class="k">${k}</span>${body}</div>`;
}
function esc(s) {
  return String(s ?? '').replace(/[&<>]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;' }[c]));
}

// Open on a proved theorem so the page shows real Lean at rest.
const first = NODES.find(n => n.status === 'proved' && n.kind === 'theorem')
  || NODES.find(n => n.status === 'proved') || NODES[0];
if (first) select(first.id);
</script>
"""


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=str(ROOT / "dag.html"))
    ap.add_argument("--config", default=None)
    args = ap.parse_args()
    data = collect(Config.load(args.config))
    payload = json.dumps(data, ensure_ascii=False).replace("</", "<\\/")
    Path(args.out).write_text(TEMPLATE.replace("__DATA__", payload), encoding="utf-8")
    print(f"wrote {args.out}  ({len(data['nodes'])} nodes, {len(data['edges'])} edges)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
