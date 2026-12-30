"""Command line interface."""

from __future__ import annotations

import argparse
import json
import os
import shutil
import signal
import sqlite3
import subprocess
import sys
import time
from pathlib import Path

from .agents.interpreter import Interpretation, Interpreter, interpretable, save_trace
from .agents.roundtrip import RoundTrip
from .agents.scout import Scout, entry_from_arxiv
from .config import Config
from .kb import KnowledgeBase, OpenProblems, Store, provenance
from .kb.open_problems import LINK_ROLES, STORED_STATUSES, StatingPass
from .kb.paper_results import PaperResults
from .kb.store import join_body
from .kb.questions import PATTERNS, check_axis, needs_axis
from .kb.curriculum import DOMAIN_BY_NAME, DOMAIN_NAMES, all_topics
from .kb.curriculum import install as install_curriculum
from .lean import DEFINITION_KINDS, LeanEnv, module_of
from .llm import estimate_cost, make_llm
from .orchestrator import Orchestrator
from .search import Corpus, Retrieval, fetch_arxiv


# Who a frontier session is (inbox_cc.sh and the other launchers set
# AFTD_AGENT): what it adds, computes or retires is recorded as theirs.
_AGENT = os.environ.get("AFTD_AGENT", "")
OPERATOR = f"operator:{_AGENT or 'claude'}"


def _p(*a):
    print(*a, flush=True)


def _domains(arg: str | None, cfg: Config) -> list[str] | None:
    """Resolve a --domain flag: None -> config default, 'all' -> every domain."""
    if arg is None:
        return list(cfg.active_domains) or None
    if arg.strip().lower() == "all":
        return None
    names = [d.strip() for d in arg.split(",") if d.strip()]
    unknown = [d for d in names if d not in DOMAIN_NAMES]
    if unknown:
        raise SystemExit(
            f"unknown domain(s) {unknown}; known: {', '.join(DOMAIN_NAMES)}"
        )
    return names


# --------------------------------------------------------------------- init
def cmd_init(args, cfg: Config) -> int:
    store = Store(cfg.db_path)
    install_curriculum(store)
    _p(f"database: {cfg.db_path}")
    _p(f"domains:  {len(store.domains())} ({', '.join(DOMAIN_NAMES)})")
    _p(f"topics:   {len(store.topics())}")
    _p(f"active:   {', '.join(cfg.active_domains) or 'all'}")
    env = LeanEnv(cfg, committed_log=lambda: [])
    try:
        env.ensure_ready()
    except Exception as e:
        _p(f"lean:     NOT READY -- {e}")
        return 1
    _p(f"lean:     {cfg.lean_dir}")
    if args.warm:
        _p("warming the REPL (import Mathlib, ~90s)...")
        t = time.time()
        r = env.elaborate("example : True := trivial")
        _p(f"          {'ok' if r.ok else 'FAILED'} in {time.time() - t:.0f}s")
        env.shutdown()
    return 0


# ---------------------------------------------------------------------- run
def cmd_run(args, cfg: Config) -> int:
    if args.iterations is not None:
        cfg.max_iterations = args.iterations
    if args.workers is not None:
        cfg.workers = args.workers
    if args.cost is not None:
        cfg.max_cost_usd = args.cost
    if args.hours is not None:
        cfg.time_budget_s = args.hours * 3600
    if args.domain is not None:
        cfg.active_domains = _domains(args.domain, cfg) or list(DOMAIN_NAMES)
    orch = Orchestrator(cfg)
    if args.topic:
        known = {t["name"] for t in orch.store.topics(orch.domains)}
        if args.topic not in known:
            raise SystemExit(
                f"unknown topic '{args.topic}' in the active domain(s); "
                f"see `aftd domains -v`"
            )
        orch.state.focus_topic = args.topic
        orch.state.topic_pinned = True
    orch.install_signal_handlers()
    try:
        orch.loop()
    except KeyboardInterrupt:
        _p("\naborted")
        orch.env.shutdown()
        return 130
    return 0


# ------------------------------------------------------------------- status
def cmd_status(args, cfg: Config) -> int:
    store = Store(cfg.db_path)
    s = store.stats()
    _p("counts:", json.dumps(s["counts"], sort_keys=True))
    _p("edges: ", s["edges"])
    t = s["tokens"]
    _p(
        f"tokens: in={t['input']:,} out={t['output']:,} "
        f"cache_read={t['cache_read']:,} cache_write={t['cache_write']:,}"
    )
    doms = _domains(args.domain, cfg)
    _p(f"shown:  {', '.join(doms) if doms else 'all domains'}")
    rows = store.coverage(doms)
    by_domain: dict[str, list] = {}
    for r in rows:
        by_domain.setdefault(r["domain"] or "(none)", []).append(r)
    for dom in sorted(by_domain):
        _p("")
        _p(f"[{dom}]")
        _p(
            f"  {'topic':<24}{'proved':>7}{'stated':>7}{'stuck':>6}{'rej':>5}{'target':>7}"
        )
        for r in sorted(by_domain[dom], key=lambda x: x["name"]):
            _p(
                f"  {r['name']:<24}{r['proved']:>7}{r['stated']:>7}{r['stuck']:>6}"
                f"{r['rejected']:>5}{r['target']:>7}"
            )
    _status_history(store, args.days)
    return 0


def _status_history(store, days: int = 0) -> None:
    """Each reading day's output since the first (kb/day.py `history`)."""
    from .kb.day import history

    rows = history(store)
    if not rows:
        return
    shown = rows[-days:] if days and days > 0 else rows
    _p("")
    _p(f"[history] {len(rows)} reading days since {rows[0]['day']} "
       "(each day runs from 20:00 the evening before)")
    _p("  proved = theorems Lean accepted that day, trusted axioms only; agents/claude/codex"
       " = who stated them;")
    _p("  defs = definitions; imported = library imports; stated = new theorems;"
       " papers read; problems listed")
    head = (f"  {'day':<11}{'proved':>7}{'agents':>7}{'claude':>7}{'codex':>6}{'defs':>6}"
            f"{'imported':>9}{'stated':>7}{'papers':>7}{'probs':>6}{'cost $':>8}")
    _p(head)
    keys = ("proved", "agents", "claude", "codex", "defs", "imported", "stated",
            "papers", "problems")

    def fmt(label: str, r: dict) -> str:
        return (f"  {label:<11}{r['proved']:>7}{r['agents']:>7}{r['claude']:>7}{r['codex']:>6}"
                f"{r['defs']:>6}{r['imported']:>9}{r['stated']:>7}{r['papers']:>7}"
                f"{r['problems']:>6}{r['cost']:>8.1f}")

    for r in shown:
        _p(fmt(r["day"], r))
    total = {k: sum(r[k] for r in rows) for k in keys}
    total["cost"] = sum(r["cost"] for r in rows)
    _p("  " + "-" * (len(head) - 2))
    _p(fmt("total", total))
    full = [r for r in rows[-8:-1]]  # the last seven whole days, today's left out
    if full:
        avg = {k: round(sum(r[k] for r in full) / len(full)) for k in keys}
        avg["cost"] = sum(r["cost"] for r in full) / len(full)
        _p(fmt("7-day avg", avg))


def cmd_domains(args, cfg: Config) -> int:
    store = Store(cfg.db_path)
    active = set(cfg.active_domains) or set(DOMAIN_NAMES)
    _p(f"{'':2}{'domain':<24}{'topics':>7}{'proved':>7}{'open':>6}{'target':>7}")
    for d in sorted(store.domains(), key=lambda x: x["domain"]):
        mark = "* " if d["domain"] in active else "  "
        _p(
            f"{mark}{d['domain']:<24}{d['topics']:>7}{d['proved']:>7}"
            f"{d['open']:>6}{d['target']:>7}"
        )
    _p(
        "\n* = active in this configuration "
        "(change with `--domain` on `run`, or `active_domains` in the config)"
    )
    if args.verbose:
        for name in sorted(DOMAIN_BY_NAME):
            d = DOMAIN_BY_NAME[name]
            _p(f"\n[{d.name}] {d.title}\n  {d.description}")
            for t in d.topics:
                _p(f"    {t.name:<24} target {t.target:>3}  {t.title}")
    return 0


def cmd_nodes(args, cfg: Config) -> int:
    store = Store(cfg.db_path)
    nodes = store.nodes(
        status=args.status.split(",") if args.status else None,
        topic=args.topic,
        limit=args.limit,
        domains=_domains(args.domain, cfg),
    )
    for n in nodes:
        deps = ", ".join(d.name for d in store.direct_deps(n.id))
        _p(f"{n.status:<9} {n.topic:<18} {n.name}")
        if args.verbose:
            _p(f"          {n.informal.strip()[:160]}")
            _p(f"          {n.statement.strip()[:200]}")
            if deps:
                _p(f"          deps: {deps}")
    _p(f"\n{len(nodes)} node(s)")
    return 0


def cmd_show(args, cfg: Config) -> int:
    store = Store(cfg.db_path)
    env = LeanEnv(cfg, committed_log=lambda: [], domain_of=store.domain_of_node)
    n = store.by_name(args.name)
    if n is None:
        _p(f"no node named {args.name}")
        return 1
    _p(Retrieval(env, store).kb_show(args.name, with_proof=True))
    _p(f"\nmodule: {env.node_module(n.name)}   file: {env.node_path(n.name)}")
    return 0


def cmd_events(args, cfg: Config) -> int:
    store = Store(cfg.db_path)
    rows = store.conn.execute(
        "SELECT ts, agent, kind, node_id, payload FROM events ORDER BY id DESC LIMIT ?",
        (args.limit,),
    ).fetchall()
    for r in reversed(rows):
        ts = time.strftime("%H:%M:%S", time.localtime(r["ts"]))
        _p(f"{ts} {r['agent']:<10} {r['kind']:<16} {(r['payload'] or '')[:args.width]}")
    return 0


# ------------------------------------------------------------------- export
def cmd_graph(args, cfg: Config) -> int:
    store = Store(cfg.db_path)
    nodes = {n.id: n for n in store.nodes(status=None)}
    colors = {
        "proved": "palegreen",
        "stated": "lightyellow",
        "stuck": "lightsalmon",
        "proving": "lightskyblue",
        "rejected": "lightgrey",
        "split": "lightgrey",
    }
    lines = [
        "digraph kb {",
        "  rankdir=LR;",
        "  node [shape=box, style=filled, fontsize=9];",
    ]
    for n in nodes.values():
        if args.hide_rejected and n.status == "rejected":
            continue
        label = n.name.replace('"', "'")
        lines.append(
            f'  "{n.id}" [label="{label}\\n({n.topic})", '
            f'fillcolor={colors.get(n.status, "white")}];'
        )
    for r in store.conn.execute("SELECT src, dst, kind FROM edges"):
        if r["src"] in nodes and r["dst"] in nodes:
            if args.hide_rejected and (
                nodes[r["src"]].status == "rejected"
                or nodes[r["dst"]].status == "rejected"
            ):
                continue
            style = " [style=dashed]" if r["kind"] == "lemma_of" else ""
            lines.append(f'  "{r["src"]}" -> "{r["dst"]}"{style};')
    lines.append("}")
    out = "\n".join(lines)
    if args.out:
        Path(args.out).write_text(out)
        _p(f"wrote {args.out}  (render with: dot -Tsvg {args.out} -o kb.svg)")
    else:
        _p(out)
    return 0


def _anchor(text: str) -> str:
    """The fragment GitHub gives a Markdown heading."""
    keep = [c for c in text.lower() if c.isalnum() or c in " -_"]
    return "".join(keep).strip().replace(" ", "-")


def cmd_export(args, cfg: Config) -> int:
    """Write a human-readable digest of everything proved, grouped by domain.

    A flat list ordered by topic name put `equilibria` between `data_structures`
    and `graphs`, so a reader had no way to see what a domain adds up to. The
    curriculum is two levels, and so is this.
    """
    store = Store(cfg.db_path)
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    nodes = store.proved_in_order()
    domain_of = {t["name"]: (t["domain"] or "(none)") for t in store.topics()}
    title_of = {t["name"]: (t["title"] or t["name"]) for t in store.topics()}

    # domain -> topic -> nodes, each in the order they were proved.
    tree: dict[str, dict[str, list]] = {}
    for n in nodes:
        dom = domain_of.get(n.topic, "(none)")
        tree.setdefault(dom, {}).setdefault(n.topic, []).append(n)

    def dom_title(name: str) -> str:
        d = DOMAIN_BY_NAME.get(name)
        return d.title if d else name

    # Domains the curriculum lists come first, in curriculum order; anything
    # left over (a topic whose domain has since been renamed) follows.
    order = [d for d in DOMAIN_NAMES if d in tree]
    order += sorted(d for d in tree if d not in DOMAIN_NAMES)

    defs = sum(1 for n in nodes if n.kind in DEFINITION_KINDS)
    lines = [
        "# AFTD knowledge base",
        "",
        f"{len(nodes)} machine-verified declarations -- {defs} definitions and "
        f"{len(nodes) - defs} theorems -- across {len(order)} domain(s).",
        "",
        "Every declaration below was elaborated by Lean 4 against Mathlib and "
        "passed `#print axioms` with only `propext`, `Classical.choice` and "
        "`Quot.sound`. Within a topic they appear in the order they were proved, "
        "so a declaration's dependencies always precede it.",
        "",
        "| Domain | Topics | Definitions | Theorems |",
        "| --- | ---: | ---: | ---: |",
    ]
    for dom in order:
        flat = [n for ns in tree[dom].values() for n in ns]
        d_defs = sum(1 for n in flat if n.kind in DEFINITION_KINDS)
        title = dom_title(dom)
        lines.append(
            f"| [{title}](#{_anchor(title)}) | {len(tree[dom])} | {d_defs} | "
            f"{len(flat) - d_defs} |"
        )
    lines.append("")

    for dom in order:
        lines += [f"## {dom_title(dom)}", ""]
        d = DOMAIN_BY_NAME.get(dom)
        if d:
            lines += [d.description, ""]
        for topic in sorted(tree[dom]):
            lines += [f"### {title_of.get(topic, topic)}", "", f"`{topic}`", ""]
            for n in tree[dom][topic]:
                deps = ", ".join(f"`{x.name}`" for x in store.direct_deps(n.id))
                lines += [
                    f"#### `{n.name}`",
                    "",
                    n.informal.strip(),
                    "",
                    "```lean",
                    n.source().strip(),
                    "```",
                    "",
                ]
                it = Interpretation.of(n)
                if it is not None:
                    lines += [
                        "<details><summary>The proof, explained</summary>",
                        "",
                        it.to_markdown(n.source(), heading="#####"),
                        "</details>",
                        "",
                    ]
                if deps:
                    lines += [f"Depends on: {deps}", ""]
    out.write_text("\n".join(lines))
    _p(f"wrote {out} ({len(nodes)} declarations, {len(order)} domain(s))")
    return 0


def cmd_verify(args, cfg: Config) -> int:
    """Independent re-verification: rebuild every proved node with `lake build`."""
    store = Store(cfg.db_path)
    kb = KnowledgeBase.open(cfg, store)
    proved = store.proved_in_order()
    if not proved:
        _p("nothing to verify")
        return 0
    for n in proved:
        kb.materialise(n)
    targets = [kb.env.node_module(n.name) for n in proved]
    _p(
        f"lake build over {len(targets)} module(s); this is slow but independent "
        f"of the REPL..."
    )
    ok, output = kb.env.lake_build(targets)
    _p(output[-4000:])
    _p("VERIFIED" if ok else "BUILD FAILED")
    return 0 if ok else 1


# ------------------------------------------------------------------- papers
def cmd_papers(args, cfg: Config) -> int:
    """Manage the literature corpus the Proposer formalizes from."""
    corpus = Corpus(cfg.papers_dir)
    action = args.action

    if action == "list":
        _p(f"corpus: {cfg.papers_dir}")
        _p(corpus.index(args.topic))
        return 0

    if action == "refs":
        # What the curriculum says should be read, so you know what to go and get.
        want = args.topic
        for domain, topic in all_topics():
            if want and topic.name != want:
                continue
            if args.domain and domain.name != args.domain:
                continue
            _p(f"[{domain.name}/{topic.name}] {topic.title}")
            for ref in topic.sources:
                _p(f"    {ref}")
        return 0

    if action == "add":
        try:
            paper = fetch_arxiv(args.ident, full_text=not args.abstract_only)
        except Exception as e:
            _p(f"failed: {type(e).__name__}: {e}")
            return 1
        dest = corpus.add_text(
            paper.text,
            slug=f"{paper.arxiv_id}-{paper.title}",
            subdir=args.subdir,
            title=paper.title,
            authors=paper.authors,
            source=f"arXiv:{paper.arxiv_id}",
            url=f"https://arxiv.org/abs/{paper.arxiv_id}",
            topics=args.topics,
        )
        body = "full text" if paper.body else "abstract only (no HTML on arXiv)"
        _p(f"{dest.relative_to(cfg.papers_dir)}  [{body}]  {paper.title}")
        return 0

    # add-file
    src = Path(args.ident)
    if not src.is_file():
        _p(f"no such file: {src}")
        return 1
    text = _read_as_text(src)
    if text is None:
        _p(
            f"cannot extract text from {src.suffix or 'that file'}. For a PDF, "
            f"install poppler (`brew install poppler`) so `pdftotext` is available, "
            f"or convert it yourself and add the .txt."
        )
        return 1
    dest = corpus.add_text(
        text,
        slug=args.slug or src.stem,
        subdir=args.subdir,
        title=args.title or src.stem.replace("-", " "),
        authors=args.authors,
        source=args.source or str(src),
        topics=args.topics,
    )
    _p(f"{dest.relative_to(cfg.papers_dir)}  ({text.count(chr(10)) + 1} lines)")
    return 0


def _read_as_text(path: Path) -> str | None:
    if path.suffix.lower() == ".pdf":
        if not shutil.which("pdftotext"):
            return None
        r = subprocess.run(
            ["pdftotext", "-layout", str(path), "-"], capture_output=True, text=True
        )
        return r.stdout if r.returncode == 0 and r.stdout.strip() else None
    try:
        return path.read_text(errors="replace")
    except OSError:
        return None


# -------------------------------------------------------------------- scout
def _date(s: str | None):
    import datetime as dt

    return dt.date.fromisoformat(s) if s else None


def cmd_scout(args, cfg: Config) -> int:
    """Read new papers for open problems: one day's reading, or named papers."""
    import datetime as dt

    store = Store(cfg.db_path)
    spent = [0.0]

    def on_usage(agent, model, usage):
        store.record_usage(agent, model, usage)
        spent[0] += estimate_cost(
            model,
            getattr(usage, "input_tokens", 0) or 0,
            getattr(usage, "output_tokens", 0) or 0,
            getattr(usage, "cache_read_input_tokens", 0) or 0,
            getattr(usage, "cache_creation_input_tokens", 0) or 0,
        )

    if args.categories is not None:
        cfg.scout_categories = [c.strip() for c in args.categories.split(",") if c.strip()]
    if args.no_venues:
        cfg.scout_venues = {}
    env = LeanEnv(cfg, committed_log=lambda: [], domain_of=store.domain_of_node)
    scout = Scout(
        cfg,
        store,
        make_llm(cfg, log=_p, on_usage=on_usage),
        corpus=Corpus(cfg.papers_dir),
        retrieval=Retrieval(env, store),
        log=_p,
    )
    if args.arxiv:
        for ident in args.arxiv:
            try:
                paper = fetch_arxiv(ident)
            except Exception as e:
                _p(f"{ident}: fetch failed: {type(e).__name__}: {e}")
                continue
            scout.read(entry_from_arxiv(paper), None, paper=paper)
        scout.export()
    else:
        until = _date(args.until) or dt.date.today()
        since = _date(args.since) or (
            until - dt.timedelta(days=args.days) if args.days else None
        )
        out = scout.run(
            since=since, until=until, max_papers=args.max_papers, dry_run=args.dry_run
        )
        if args.dry_run:
            _p("\n".join(out["candidates"]) or "(nothing new)")
    _p(f"spent ~${spent[0]:.2f}")
    if cfg.open_problems_md and not args.dry_run:
        _p(f"list: {cfg.open_problems_md}")
    return 0


def cmd_live(args, cfg: Config) -> int:
    """The status page's data (aftd/status.py): no names, no costs."""
    from .status import snapshot

    text = json.dumps(snapshot(cfg), indent=1, ensure_ascii=False)
    if args.out:
        out = Path(args.out)
        out.parent.mkdir(parents=True, exist_ok=True)
        tmp = out.with_suffix(".tmp")
        tmp.write_text(text + "\n")
        tmp.replace(out)
    else:
        print(text)
    return 0


def cmd_daemon(args, cfg: Config) -> int:
    """The agents proving all day (aftd/daemon.py)."""
    import time as _t

    from .daemon import Daemon, pick_cores, window_day

    dm = Daemon(cfg, log=_p, lane=args.lane)
    if args.action == "run":
        return dm.run()
    if args.action == "cores":
        info = dm.info()
        cores = info.get("cores") if dm.running() and info.get("cores") else pick_cores(cfg.daemon_cores)
        print(",".join(str(c) for c in cores))
        return 0
    if args.action == "status":
        for ln in dm.lanes():
            info, run = ln.info(), ln.running()
            day = info.get("day") or window_day(_t.time(), cfg.daemon_publish)
            cap = ln.cap()
            _p(f"{ln.lane}: " + ("running" if run else "not running")
               + (" (stopped: daemon.off)" if ln.off_path.exists() else ""))
            if run:
                _p(f"  pid {info.get('pid')}, day {day}"
                   + (f", cores {info.get('cores')}" if info.get("cores") else ""))
            if ln.lane != "scheduler":
                _p(f"  spent today ${ln.spent(day):.2f} of ${cap:g}; publish at {cfg.daemon_publish}")
        return 0
    _p(getattr(dm, args.action)())
    return 0


def cmd_daily(args, cfg: Config) -> int:
    """One day: read, formalize, triage, prove, explain, publish."""
    from .daily import Daily

    if args.hours is not None:
        cfg.daily_hours = args.hours
    if args.cost is not None:
        cfg.daily_cost_usd = args.cost
    if args.problems is not None:
        cfg.daily_formalize = args.problems
    if args.max_papers is not None:
        cfg.scout_max_papers = args.max_papers
    report = Daily(
        cfg,
        log=_p,
        publish=not args.no_publish,
        commit=not args.no_commit,
        scout=not args.no_scout,
        explain=not args.no_explain,
        # The day the driver fixed at its start: a step that runs past midnight
        # still belongs to it (its News, its commit, what it proved).
        day=os.environ.get("AFTD_DAY") or None,
    ).run(args.phase)
    return 0 if report.published != "failed" else 1


def cmd_add(args, cfg: Config) -> int:
    """Insert statements, and proofs, written outside the agents -- by an operator
    or by Claude Code taking over -- through the same Lean gates.

    The spec is a JSON list. Each item: name, kind, topic, statement, informal,
    provenance (literature: a formalization of a published result, with a
    source naming paper and theorem; original: new here, with the related work
    as source; erratum: corrects the published claim its source names; lemma),
    and optionally body (definitions), doc, depends_on, proof, helpers,
    source, rationale, plan, open_problem ("OP-n"),
    open_problem_role (statement | negation | partial | definition), paper_result ("PR-n":
    a result a paper proves, which the item states; its proof sketch is the
    plan unless the item gives one), prover (agents |
    claude: who should prove it -- the agents' Prover skips statements
    assigned to claude), thread ("RT-n": the research thread it is added
    for, see `aftd thread`), approach (what the proof does, or why it failed --
    kept in memory either way), and -- required for an `original` theorem not
    tied to an open problem -- axis, baseline, delta (what known result it varies,
    along which axis, and what changed; see aftd/kb/questions.py) and pattern
    (how the question was found: one of PATTERNS there, see the skill
    .claude/skills/pose-research-questions), with optionally evidence (what
    the computations showed) and evidence_ids (the ids `aftd compute`
    printed), and advance (one sentence: what a result adds beyond the
    literature, which makes it research-level -- see aftd/kb/research.py). An
    item whose name is already in the knowledge base is only given its proof,
    its prover and/or its advance. A theorem without a proof
    goes in unproved, marked as such.

    Memory applies here as everywhere: a statement already refused (under any
    name) is refused again, with the reason and what would allow a retry.
    `--override-memory REASON` goes past it, and the reason is recorded.

    The faithfulness round trip runs on every new literature, original or
    erratum statement: these are what a reader takes as results, and the
    frontier agents' went in unchecked until 2026-10-27, when an audit of the
    research-level results found that 315 such theorems had had it once.
    A statement it fails is not stored; fix the English or the Lean. Lemmas
    are checked through the statements they serve. `--roundtrip` runs it on
    every new item, `--no-roundtrip` on none.
    """
    try:
        items = json.loads(_read_arg(args.spec if args.spec.startswith("@") else "@" + args.spec))
    except (OSError, UnicodeError) as exc:
        _p(f"cannot read add spec {args.spec}: {exc}")
        return 1
    except json.JSONDecodeError as exc:
        _p(f"invalid add spec JSON: {exc}")
        return 1
    if not isinstance(items, list) or not all(isinstance(item, dict) for item in items):
        _p("add spec must be a JSON list of objects")
        return 1
    return _add_items(items, args, cfg)


# The statements `aftd add` round-trips by default: those that claim something
# about a source, or are new here.
ROUNDTRIP_PROVENANCES = ("literature", "original", "erratum")


def _roundtrip_mode(arg) -> str:
    """`aftd add` passes "claims" (the default), "all" or "off"; `aftd import` a bool."""
    return {True: "all", False: "off", None: "off"}.get(arg, arg)


def _roundtrips(mode: str, meta: dict) -> bool:
    """Whether a new item with this `meta` is round-tripped: never someone
    else's Lean (`lean_from`, which `aftd import` checks against its source)."""
    if mode == "off" or meta.get("lean_from"):
        return False
    return mode == "all" or meta.get("provenance") in ROUNDTRIP_PROVENANCES


def _add_items(items: list[dict], args, cfg: Config) -> int:
    """`aftd add` on a list of items; `aftd import` gives it items that carry
    `lean_from`, whose proof must compile here before anything is stored."""
    import datetime as dt
    from dataclasses import replace

    store = Store(cfg.db_path)
    ops = OpenProblems(store)
    results = PaperResults(store)
    failures = 0
    batch = max(1, getattr(args, "batch", 1) or 1)
    # What to do once a queued node's batch is built: name, item, freshness.
    waiting: dict[str, tuple[str, dict, bool]] = {}

    def finish_proof(name: str, it: dict, node, fresh: bool, ok: bool, why: str,
                     record: bool = True) -> None:
        nonlocal failures
        if record:
            kb.memory.record_attempt(
                kind="prove", outcome="proved" if ok else "failed", node=node,
                agent=args.origin, channel="" if ok else "failed_path",
                approach=it.get("approach", "") or (
                    f"imported from {node.meta['lean_from'].get('url') or node.meta['lean_from'].get('repo')}"
                    if node.meta.get("lean_from") else ""),
                error_excerpt=why[-2000:],
                meta={"candidate": (it.get("helpers", "") + "\n\n" + it["proof"]).strip()[:8000],
                      "topic": node.topic},
            )
        if ok:
            _p(f"proved {name}")
            return
        failures += 1
        _p(f"FAILED to prove {name}:\n{why[:3000]}")
        stored = store.get(node.id)
        if stored is not None and stored.meta.get("lean_from") and fresh:
            # Only what our own `lake build` accepts goes in. The
            # statement was elaborated in the REPL, which has the
            # whole knowledge base loaded; its module, built on
            # its own, did not pass. Nothing of it stays, so a
            # fixed import can bring it in.
            store.remove_node(node.id)
            _p(f"   {name}: nothing stored")
        elif stored is not None and stored.meta.get("lean_from"):
            # Stated before this import, but not with their proof:
            # the record of whose Lean it is goes, and the agents
            # leave it alone.
            m = {k: v for k, v in stored.meta.items() if k != "lean_from"}
            m.update(assigned_prover="claude", import_failed=why[-500:])
            store.update(node.id, meta=m)

    def settle(node, why: str | None, record: bool = True) -> None:
        """One node of a batch, as soon as the knowledge base has settled it."""
        nonlocal failures
        name, it, fresh = waiting.pop(node.id)
        if it.get("proof"):
            finish_proof(name, it, node, fresh, why is None, why or "", record=record)
        elif why is None:
            _p(f"added {name} [proved]")
        else:
            failures += 1
            _p(f"FAILED {name}: {why[:3000]}")

    try:
        kb = KnowledgeBase.open(cfg, store, log=lambda m: _p("   " + m))
        kb.env.ensure_ready()
        if batch > 1:
            kb.defer_offline()
        rt_mode = _roundtrip_mode(args.roundtrip)
        rt = RoundTrip(cfg, make_llm(cfg, log=_p), store, log=_p, env=kb.env) if rt_mode != "off" else None
        day = os.environ.get("AFTD_DAY") or dt.date.today().isoformat()
        for it in items:
            kb.env.deadline = None  # the build below is not the last entry's time
            if kb.n_queued >= batch:
                _p(f"building {kb.n_queued} module(s) together")
                kb.flush_offline(after=settle)
            name = it.get("name", "").strip()
            node = store.by_name(name)
            fresh = node is None
            limit = getattr(cfg, "add_entry_minutes", 0) * 60
            kb.env.deadline = time.time() + limit if limit > 0 else None
            if node is None:
                problem = ops.get(it["open_problem"]) if it.get("open_problem") else None
                if it.get("open_problem") and problem is None:
                    _p(f"FAILED {name}: no list entry {it['open_problem']}")
                    failures += 1
                    continue
                role = it.get("open_problem_role") or "statement"
                result = results.get(it["paper_result"]) if it.get("paper_result") else None
                if it.get("paper_result") and result is None:
                    _p(f"FAILED {name}: no paper result {it['paper_result']}")
                    failures += 1
                    continue
                meta = {k: it[k].strip() for k in ("provenance", "source", "rationale", "plan",
                                                   "pattern", "evidence", "advance")
                        if isinstance(it.get(k), str) and it[k].strip()}
                why = _question_refusal(it, meta, store)
                if why:
                    _p(f"FAILED {name}: {why}")
                    failures += 1
                    continue
                if result is not None:
                    meta["paper_result"] = result.ref
                    meta.setdefault("plan", f"Follow the paper's proof ({result.source} "
                                            f"{result.location}): {result.proof_sketch}")
                if isinstance(it.get("lean_from"), dict):
                    meta["lean_from"] = it["lean_from"]
                if it.get("helpers"):
                    # In front of its statement from the start: the notation
                    # it is written in.
                    meta["helpers"] = it["helpers"]
                why = provenance.check(meta)
                if why:
                    _p(f"FAILED {name}: {why}")
                    failures += 1
                    continue
                if problem is not None:
                    meta["open_problem_id"] = problem.id
                why = check_axis(kb, name=name, kind=it.get("kind", "theorem"),
                                 statement=it.get("statement", ""), item=it, meta=meta)
                if why:
                    _p(f"FAILED {name}: {why}")
                    failures += 1
                    continue
                if args.daily:
                    meta["daily"] = day
                # Filed only once the statement is in the knowledge base: on
                # 2026-10-28 a refused add left an inbox item for a node that
                # never existed.
                keep = _assign_prover(meta, it, name, store, cfg, day, file_item=False)
                if it.get("thread"):
                    why = _thread_refusal(it["thread"], store)
                    if why:
                        _p(f"FAILED {name}: {why}")
                        failures += 1
                        continue
                    meta["thread"] = it["thread"].strip().upper()
                if problem is not None:
                    meta.update(open_problem_id=problem.id, open_problem_role=role)
                    if role in ("statement", "negation"):
                        meta.update(open_problem=True, max_decompositions=6)
                if meta.get("lean_from") and it.get("proof"):
                    # Someone else's proof is compiled before anything is stored:
                    # one that does not build here leaves no trace in the queue.
                    pre = kb.check_source(it.get("statement", ""), it["proof"],
                                          it.get("helpers", ""), timeout=cfg.import_check_timeout)
                    if not pre.verified:
                        _p(f"FAILED {name}: the imported proof does not compile here"
                           + (f" (over import_check_timeout, {cfg.import_check_timeout}s)"
                              if pre.timed_out else "") + f"\n{pre.report()[:3000]}")
                        failures += 1
                        continue
                if rt is not None and _roundtrips(rt_mode, meta):
                    lean = (it["statement"].strip() if it.get("kind", "theorem") == "theorem"
                            else f"{it['statement'].strip()} {it.get('body', '').strip()}")
                    res = rt.check(name=name, kind=it.get("kind", "theorem"), lean=lean,
                                   informal=it.get("informal", ""), helpers=meta.get("helpers", ""))
                    meta["roundtrip"] = res.to_meta()
                    if not res.ok and res.verdict != "error":
                        _p(f"FAILED {name}: round trip\n{res.report()}")
                        failures += 1
                        continue
                try:
                    res = kb.add_declaration(
                        name=name, kind=it.get("kind", "theorem"), topic=it.get("topic", ""),
                        statement=it.get("statement", ""), body=it.get("body", ""),
                        informal=it.get("informal", ""), doc=it.get("doc", ""),
                        depends_on=it.get("depends_on") or [], interest=float(it.get("interest", 3)),
                        origin=args.origin, meta=meta, override_memory=args.override_memory or "",
                    )
                except sqlite3.IntegrityError as exc:
                    # Another session may insert this name during Lean checking.
                    if str(exc) != "UNIQUE constraint failed: nodes.name":
                        raise
                    node = store.by_name(name)
                    if node is None:
                        raise
                    fresh = False
                    _p(f"{name} was added meanwhile; using the existing node")
                else:
                    if not res.ok or res.node is None:
                        # The other session may also win before the second
                        # lookup inside add_declaration, without an exception.
                        if res.reason != f"'{name}' is already a knowledge-base node":
                            _p(f"FAILED {name}: {res.reason}")
                            failures += 1
                            continue
                        node = store.by_name(name)
                        if node is None:
                            _p(f"FAILED {name}: {res.reason}")
                            failures += 1
                            continue
                        fresh = False
                        _p(f"{name} was added meanwhile; using the existing node")
                    else:
                        node = res.node
                        if keep and node.kind == "theorem":
                            _file_kept(it, name, store)
                        if problem is not None:
                            ops.link(problem.id, name, role)
                        if result is not None:
                            results.link(result.id, name)
                        if kb.queued(node.id):
                            waiting[node.id] = (name, it, fresh)
                            _p(f"added {name} [queued for the batch build]")
                            continue
                        _p(f"added {name} [{node.status}]")
            if not fresh and node.kind in DEFINITION_KINDS and kb.definition_pending(node):
                if any(it.get(k) and it[k].strip() != getattr(node, f).strip()
                       for k, f in (("statement", "statement"), ("body", "proof"))):
                    why = "a different definition of this name is stored, not built yet"
                else:
                    why = kb.resume_definition(node)
                if why:
                    _p(f"FAILED {name}: {why}")
                    failures += 1
                    continue
                if kb.queued(node.id):
                    waiting[node.id] = (name, it, fresh)
                    _p(f"resumed {name} [queued for the batch build]")
                    continue
                node = store.get(node.id) or node
                _p(f"resumed {name} [{node.status}]")
            if not fresh:
                meta = dict(node.meta)
                if args.daily and not meta.get("daily") and it.get("proof"):
                    # Proved on the day's account: the day's report and commit include it.
                    meta["daily"] = day
                _assign_prover(meta, it, name, store, cfg, day)
                # A proof can use lemmas added with it: they are not proved yet
                # (queued for the batch build), so only these edges give the
                # module their imports.
                known = {d.id for d in store.direct_deps(node.id)}
                why = ""
                for dep_name in it.get("depends_on") or []:
                    dep = store.by_name(dep_name)
                    if dep is None:
                        why = f"depends on {dep_name}, which is not in the knowledge base"
                    elif dep.id not in known and dep.id != node.id:
                        try:
                            store.add_edge(dep.id, node.id)
                        except ValueError as e:
                            why = f"depends on {dep_name}: {e}"
                if why:
                    _p(f"FAILED {name}: {why}")
                    failures += 1
                    continue
                if it.get("thread"):
                    why = _thread_refusal(it["thread"], store)
                    if why:
                        _p(f"FAILED {name}: {why}")
                        failures += 1
                        continue
                    meta["thread"] = it["thread"].strip().upper()
                if isinstance(it.get("advance"), str) and it["advance"].strip():
                    meta["advance"] = it["advance"].strip()
                if meta != node.meta:
                    store.update(node.id, meta=meta)
                    node = store.get(node.id)
                    if "proof" not in it:
                        _p(f"updated {name}")
                if isinstance(it.get("lean_from"), dict) and it.get("proof"):
                    if node.status == "proved":
                        _p(f"{name} is already proved here; its proof is not replaced")
                        continue
                    why = provenance.check({**node.meta, "lean_from": it["lean_from"]})
                    if why:
                        _p(f"FAILED {name}: {why}")
                        failures += 1
                        continue
                    # Only on the candidate: the store gets it with the proof.
                    node = replace(node, meta={**node.meta, "lean_from": it["lean_from"]})
            pre = None
            if it.get("proof") and node.status != "proved" and node.meta.get("lean_from"):
                pre = kb.check_source(node.statement, it["proof"], it.get("helpers", ""),
                                      timeout=cfg.import_check_timeout)
            if it.get("proof") and node.status != "proved":
                ok = kb.accept_proof(node, it["proof"], it.get("helpers", ""), check=pre)
                if ok and kb.last_proof_retained:
                    _p(f"{name} was proved meanwhile; kept its accepted proof")
                    continue
                if ok and kb.queued(node.id):
                    waiting[node.id] = (name, it, fresh)
                    _p(f"queued {name} for the batch build")
                    continue
                why = "" if ok else (kb.last_rejection or kb.verify_proof(
                    node, it["proof"], it.get("helpers", "")).report())
                finish_proof(name, it, node, fresh, ok, why)
        kb.env.deadline = None
        if kb.n_queued:
            _p(f"building {kb.n_queued} module(s) together")
            kb.flush_offline(after=settle)
        kb.env.shutdown()
    finally:
        if waiting:
            # Stopped before their batch was built: nothing of them counts, and
            # memory is not told they failed, since they were never tried.
            kb.abandon_offline(kb.INTERRUPTED_BATCH,
                               after=lambda node, why: settle(node, why, record=False))
    _p(f"{len(items) - failures} of {len(items)} done")
    return 1 if failures else 0


def _assign_prover(meta: dict, it: dict, name: str, store: Store, cfg: Config, day: str,
                   file_item: bool = True) -> bool:
    """`"prover"` of an item. One Claude Code keeps is an item of its inbox
    (aftd/kb/inbox.py), until it proves or returns it. With `file_item` off,
    only whether it is kept is returned: a new statement is filed once it is
    in the knowledge base (`_file_kept`)."""
    who = it.get("prover")
    if who not in ("agents", "claude"):
        return False
    keep = (who == "claude" and meta.get("assigned_prover") != "claude"
            and not it.get("proof"))
    if keep:
        meta["kept_on"] = day
        if file_item:
            _file_kept(it, name, store)
    meta["assigned_prover"] = who
    return keep


def _file_kept(it: dict, name: str, store: Store) -> None:
    from .kb.inbox import Inbox

    Inbox(store).add("prove", name, title=str(it.get("informal") or "")[:200],
                     why="kept by Claude Code to prove itself"
                     + (f" ({it['thread']})" if it.get("thread") else ""),
                     from_agent="claude")


def _thread_refusal(ref: str, store: Store) -> str:
    """Why an item cannot be added to research thread `ref`, or ''."""
    from .kb.threads import Threads

    t = Threads(store).get(ref)
    if t is None:
        return f"no research thread {ref}"
    if t.status == "closed":
        return f"{t.ref} is closed ({t.status_note})"
    return ""


def cmd_import(args, cfg: Config) -> int:
    """Bring in Lean proofs written by someone else, say exactly where they come
    from, and compile them here.

    The spec is a JSON list. Each item is an `aftd add` item (name, kind,
    topic, statement, proof, helpers, informal, provenance, source, ...) plus
    where its Lean comes from:

      repo     the repository URL, as cited (https://github.com/owner/name)
      commit   the full 40-hex commit the files are read at
      path     the file the declaration is in (or `paths`, a list)
      from     the original's name, when ours differs: "Foo.bar", or a map
               {our name: their name} covering helpers too ("@path:line"
               for a declaration Lean named, such as an anonymous instance)
      context  the file context written out in front of the declaration as
               `cmd in` lines (`open`, `variable`, ...); each must be in the
               cited file, and making it explicit does not count as a change
      clone    optional: a local clone to read from instead of GitHub
      authors, license   optional: read from the file header and the
               repository's LICENSE; given ones must agree with LICENSE

    Code then finds each declaration we compile in the cited files and records
    it as verbatim, adapted (with the diff) or added here; the main one must be
    there. Provenance defaults to `literature` with the repository as source;
    an import is never `original`. The files are read, never run: metaprograms
    (`#eval`, `run_cmd`, `elab`, `initialize`, ...) are refused before Lean sees
    them, and so is anything over the budget (`import_max_lines`,
    `import_max_heartbeats`, `import_check_timeout`).

    The proof is then compiled against our Lean and Mathlib: in the REPL with
    its axioms checked, before anything is stored, then its module with
    `lake build`, before it counts as proved. A proof
    written for another Mathlib often needs adapting; adapt it in the spec, and
    the diff shows on the result's page. `--estimate` does everything but Lean:
    fetch, compare, license, budget. `--batch N` checks each proof in the REPL
    as it comes, but builds up to N modules in one `lake build`: a fresh `lean`
    here spends minutes loading Mathlib, and in one build only the first does.
    A module that does not build takes what imports it along; nothing of them
    is kept.
    """
    import datetime as dt
    import re

    from .kb import lean_import as li
    from .kb.knowledge_base import proof_source

    items = json.loads(_read_arg(args.spec if args.spec.startswith("@") else "@" + args.spec))
    lean_dir = Path(cfg.lean_dir)
    toolchain = (lean_dir / "lean-toolchain").read_text().strip()
    rev = re.search(r'name = "mathlib"[^\[]*?rev = "([^"]+)"', (lean_dir / "lakefile.toml").read_text(), re.S)
    against = f"{toolchain}, Mathlib {rev.group(1) if rev else '?'}"
    cache = Path(cfg.db_path).parent / "imports"
    day = dt.date.today().isoformat()
    ready, failures = [], 0
    for it in items:
        name = (it.get("name") or "").strip()
        try:
            kind = it.get("kind", "theorem")
            if kind in DEFINITION_KINDS:
                if it.get("helpers") and not li.syntax_only(it["helpers"]):
                    raise li.ImportRefused("a definition is imported on its own: in front of it, "
                                           "notation and `open` only")
                ours = f"{it.get('statement', '').strip()} {it.get('body', '').strip()}"
            elif not it.get("proof"):
                raise li.ImportRefused("no `proof`: an import brings someone's proof")
            else:
                ours = proof_source(it.get("statement", ""), it["proof"], it.get("helpers", ""))
            why = li.refusals(ours, cfg.import_max_lines, cfg.import_max_heartbeats)
            if why:
                raise li.ImportRefused("; ".join(why))
            paths = it.get("paths") or ([it["path"]] if it.get("path") else [])
            src = li.fetch(it.get("repo", ""), it.get("commit", ""), paths,
                           clone=it.get("clone", ""), cache=cache)
            renames = it.get("from") or {}
            if isinstance(renames, str):
                renames = {name: renames}
            context = [c for c in it.get("context") or [] if isinstance(c, str)]
            # Names the spec moved (`renamed`: original -> here) are looked
            # for in the original as they are written there.
            undo = [(re.compile(rf"(?<![\w.']){re.escape(new)}(?![\w'!?])"), old)
                    for old, new in (it.get("renamed") or {}).items()]
            original = [c for c in context]
            for rx, old in undo:
                original = [rx.sub(old, c) for c in original]
            gone = li.missing_context(src, original)
            if gone:
                raise li.ImportRefused(f"context not in {', '.join(src.files)}: {gone[0][:200]}")
            decls = li.compare(src, ours, renames, context)
            main = next((d for d in decls if d["name"] == name), None)
            if main is None:
                raise li.ImportRefused(f"the statement does not declare `{name}`")
            if main["status"] == "added":
                raise li.ImportRefused(
                    f"`{renames.get(name, name)}` is not declared in {', '.join(src.files)} at "
                    f"{src.commit[:12]}; name the original with `from`")
            copyright_, authors = li.header_of(src.files[main["path"]])
            authors = (it.get("authors") or authors).strip()
            if not authors:
                raise li.ImportRefused(f"no `Authors:` line in {main['path']}; give `authors`")
            found = li.license_of(src.license_text)
            lic = (it.get("license") or found).strip()
            if it.get("license") and found and it["license"].strip() != found:
                raise li.ImportRefused(f"`license` says {it['license']}, the LICENSE at "
                                       f"{src.commit[:12]} is {found}")
            if not lic:
                raise li.ImportRefused(
                    "no license found at that commit, and code without one may not be "
                    "republished; if the authors allowed it, give `license` and --license-note")
            if lic not in li.PERMISSIVE and not args.license_note:
                raise li.ImportRefused(
                    f"{lic} is not one of {', '.join(li.PERMISSIVE)}: the module is republished "
                    "in the public repository; --license-note says why that is allowed")
            lf = li.record(src, decls, authors=authors, copyright=copyright_, license=lic,
                           compiled_against=against, date=day,
                           license_note=args.license_note if lic not in li.PERMISSIVE else "")
        except li.ImportRefused as e:
            _p(f"FAILED {name or '(no name)'}: {e}")
            failures += 1
            continue
        lines = len([l for l in ours.splitlines() if l.strip()])
        _p(f"{name}: {lf['url'] or src.repo}")
        _p(f"   by {authors} ({lic}); {lines} lines; {li.summary(lf)}")
        if src.toolchain and src.toolchain != toolchain:
            _p(f"   written for {src.toolchain}, compiled here against {against}")
        for d in decls:
            where = f"{d['from']} ({d['path']}:{d['line']})" if d.get("from") else ""
            _p(f"   {d['status']:9s} {d['name']}  {where}")
            if d.get("diff") and (args.estimate or args.show_diff):
                print("\n".join("      " + l for l in d["diff"].splitlines()))
        item = {k: v for k, v in it.items()
                if k not in ("repo", "commit", "path", "paths", "from", "clone", "authors", "license",
                             "context", "context_notes")}
        item.setdefault("provenance", "literature")
        if item["provenance"] == "literature" and not item.get("source"):
            item["source"] = f"{src.repo}, `{main['from']}` ({main['path']} at {src.commit[:12]})"
        item["lean_from"] = lf
        ready.append(item)
    if args.estimate:
        _p(f"{len(ready)} of {len(items)} ready to compile; nothing was compiled (--estimate)")
        return 1 if failures else 0
    if not ready:
        return 1
    return 1 if (_add_items(ready, args, cfg) or failures) else 0


def cmd_provenance(args, cfg: Config) -> int:
    """Where each result comes from: list the nodes that do not say, or relabel.

    `set` reads a JSON list of {name, provenance, source}; it changes only the
    node's meta and the provenance line of its Lean module, so it needs no Lean."""
    store = Store(cfg.db_path)
    if args.action == "missing":
        bad = [(n, provenance.check(n.meta or {})) for n in store.nodes()
               if n.status not in ("rejected", "split")]
        bad = [(n, why) for n, why in bad if why]
        for n, why in bad:
            print(f"{n.name}\t{n.status}\t{n.topic}\t{why}")
        _p(f"{len(bad)} node(s) without a proper provenance")
        return 0
    items = json.loads(_read_arg(args.spec if args.spec.startswith("@") else "@" + args.spec))
    failures = 0
    for it in items:
        node = store.by_name(it.get("name", ""))
        if node is None:
            _p(f"FAILED {it.get('name')!r}: not in the knowledge base")
            failures += 1
            continue
        meta = dict(node.meta or {})
        for k in ("provenance", "source"):
            if isinstance(it.get(k), str):
                meta[k] = it[k].strip()
        why = provenance.check(meta)
        if why:
            _p(f"FAILED {node.name}: {why}")
            failures += 1
            continue
        if meta != node.meta:
            store.update(node.id, meta=meta)
        path = Path(cfg.lean_dir) / (module_of(node.name, store.domain_of_node(node.name))
                                     .replace(".", "/") + ".lean")
        stamped = not args.meta_only and provenance.restamp(path, meta)
        _p(f"{node.name}: {meta['provenance']}" + (" (module restamped)" if stamped else ""))
    return 1 if failures else 0


def cmd_problems(args, cfg: Config) -> int:
    """The open-problem list: read it, export it, and curate it by hand."""
    store = Store(cfg.db_path)
    ops = OpenProblems(store)
    act = args.action

    if act == "list":
        items = ops.all(
            status=args.status.split(",") if args.status else None, topic=args.topic
        )
        for p in items:
            _p(f"{p.one_line()} [{ops.effective_status(p)}]")
            if args.verbose:
                _p(f"    {p.statement}")
        _p(f"({len(items)} entr{'y' if len(items) == 1 else 'ies'})")
        return 0

    if act == "stating":
        if args.ident not in ("start", "done"):
            _p("usage: aftd problems stating start|done")
            return 1
        StatingPass(cfg.db_path.parent / "stating.json").mark(args.ident)
        if args.ident == "done":
            _p("the formalize lane takes what you left")
            return 0
        _p("the formalize lane waits for your pick")
        busy = [p.ref for p in ops.all(status=["open", "formalized"])
                if time.time() - float(p.meta.get("agents_stating") or 0) < 2 * 3600]
        if busy:
            _p(f"it is finishing {', '.join(busy)}: leave {'it' if len(busy) == 1 else 'them'}")
        return 0

    if act == "papers":
        for r in ops.papers(args.limit):
            _p(f"{r['arxiv_id']:<12} {r['verdict']:<16} {r['n_problems']:>2}  {r['title'][:80]}")
        return 0

    if act == "export":
        out = Path(args.out) if args.out else cfg.open_problems_md
        if out is None:
            _p("no output path: pass --out")
            return 1
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(ops.markdown())
        _p(f"wrote {out}")
        return 0

    if act == "add":
        if not (args.title and args.statement):
            _p("add needs --title and --statement")
            return 1
        p = ops.add(
            title=args.title,
            statement=_read_arg(args.statement),
            origin=args.origin,
            source=args.source,
            location=args.location,
            quote=args.quote,
            rationale=args.rationale,
            topic=args.topic or "",
            tractability=args.tractability,
            interest=args.interest,
            formalization=args.formalization,
            found_by="operator",
        )
        _p(f"added {p.one_line()}")
        return 0

    p = ops.get(args.ident)
    if p is None:
        _p(f"no open problem {args.ident!r}")
        return 1

    if act == "show":
        _p(f"{p.ref}  {p.title}")
        _p(f"  status   {ops.effective_status(p)} (stored: {p.status})")
        _p(f"  origin   {p.origin}, found by {p.found_by} "
           f"{time.strftime('%Y-%m-%d', time.localtime(p.found_at))}")
        _p(f"  topic    {p.topic}   tractability {p.tractability}/5   interest {p.interest}/5")
        _p(f"  source   {p.cite()}  {p.source_title}")
        _p(f"\n{p.statement}\n")
        for label, val in (("quote", p.quote), ("why", p.rationale),
                           ("in Lean", p.formalization), ("note", p.status_note)):
            if val:
                _p(f"  {label}: {val}")
        for l in p.links:
            n = store.by_name(l["node"])
            _p(f"  node {l['node']} ({l['role']}): {n.status if n else 'missing'}")
        return 0

    if act == "set-status":
        if args.value not in STORED_STATUSES:
            _p(f"status must be one of {', '.join(STORED_STATUSES)} (the others are "
               f"derived from linked nodes)")
            return 1
        ops.set_status(p.id, args.value, args.note or "")
        _p(f"{p.ref} -> {args.value}")
    elif act == "link":
        if store.by_name(args.value) is None:
            _p(f"no node named {args.value!r}")
            return 1
        ops.link(p.id, args.value, args.role)
        _p(f"{p.ref} <- {args.value} ({args.role})")
    if cfg.open_problems_md:
        cfg.open_problems_md.write_text(ops.markdown())
    return 0


def cmd_memory(args, cfg: Config) -> int:
    """The long-term memory: everything tried, not only what succeeded.

    search   statements with a verdict, then attempts and experiments
    open     everything handed up to Claude Code and not resolved (inbox.py)
    show     one statement (node name or fingerprint): its verdict and every
             attempt, with the raw tool-call trail of each (`--trail`)
    unblock  let a refused statement be tried again (give the reason)
    backfill carry the existing database's history into memory (repeatable)
    stats    counts by verdict and by attempt outcome
    """
    from .kb.memory import Memory

    store = Store(cfg.db_path)
    mem = Memory(cfg, store)
    act = args.action
    if act == "search":
        _p(mem.search_all(args.query, topic=args.topic, verdict=args.verdict, limit=args.limit))
        return 0
    if act == "open":
        _p(mem.open_text(args.query or "", limit=args.limit))
        return 0
    if act == "stats":
        st = mem.stats()
        _p("verdicts:")
        for k, v in sorted(st["verdicts"].items()):
            _p(f"  {k:<16}{v:>6}")
        _p("attempts:")
        for k, v in sorted(st["attempts"].items()):
            _p(f"  {k:<28}{v:>6}")
        return 0
    if act == "backfill":
        _p(f"backfilled: {mem.backfill()}")
        return 0
    if not args.query:
        _p(f"{act} needs a node name or a fingerprint")
        return 1
    node = store.by_name(args.query)
    fp = mem.node_fp(node) if node else args.query
    if act == "unblock":
        if not args.reason:
            _p("unblock needs --reason")
            return 1
        row = mem.get(node.meta.get("retry_of") or fp) if node else mem.get(fp)
        if row is None or not mem.unblock(row["fingerprint"], args.reason):
            _p(f"memory has no verdict on {args.query!r}")
            return 1
        _p(f"unblocked {row['fingerprint']} ({', '.join(row['names'])}): {args.reason}")
        return 0
    row = mem.get(fp)
    if row is not None:
        _p(mem.explain(row))
        _p("")
    attempts = mem.attempts(fingerprint=fp, node_id=node.id if node else "")
    if not attempts and row is None:
        _p(f"nothing in memory about {args.query!r}")
        return 1
    for a in attempts:
        _p(mem.attempt_line(a))
        m = a["meta"]
        for k in ("stuck_at", "avoids"):
            if m.get(k):
                _p(f"    {k}: {m[k]}")
        for r in m.get("ruled_out") or []:
            _p(f"    ruled out: {r}")
        if args.trail and m.get("candidate"):
            _p("    last candidate:\n" + "\n".join("      " + l for l in m["candidate"].splitlines()))
        ev = m.get("events") or []
        if args.trail and len(ev) == 2 and ev[1] >= ev[0]:
            for e in store.conn.execute(
                "SELECT ts, agent, kind, payload FROM events WHERE id BETWEEN ? AND ?"
                " AND kind='tool_call' ORDER BY id", (ev[0], ev[1])):
                d = json.loads(e["payload"])
                _p(f"      [{d.get('tool')}] {json.dumps(d.get('input'))[:300]}")
                _p(f"        -> {str(d.get('output'))[:300]}")
    return 0


# -------------------------------------------------------------------- audit
def cmd_audit(args, cfg: Config) -> int:
    """Re-run the round-trip check over nodes already in the knowledge base.

    The gate only ever sees statements as they are proposed. This is how you
    check what is already there -- everything added before the gate existed, and
    anything whose check errored out at the time.
    """
    store = Store(cfg.db_path)
    # Without --lean the two signatures are compared by a model alone. That is
    # weaker than letting Lean try to derive one from the other, but it starts
    # instantly instead of paying 90s to warm a REPL.
    env = None
    if args.lean:
        env = KnowledgeBase.open(cfg, store).env
        _p("warming the Lean environment for the equivalence probe (~90s)...")
        env.ensure_ready()
    rt = RoundTrip(cfg, make_llm(cfg, log=_p), store, log=_p, env=env)
    if args.name:
        nodes = [n for n in (store.by_name(args.name),) if n]
        if not nodes:
            _p(f"no node named {args.name}")
            return 1
    else:
        candidates = store.nodes(
            status=["stated", "proved", "stuck"],
            topic=args.topic,
            domains=_domains(args.domain, cfg),
            limit=args.limit,
        )
        nodes = [
            n
            for n in candidates
            if args.all
            or (n.meta.get("roundtrip") or {}).get("verdict")
            not in ("faithful", "imprecise")
        ]
    if not nodes:
        _p("nothing to audit (use --all to re-check nodes that already passed)")
        return 0

    flagged = 0
    for n in nodes:
        # A theorem is read back from its statement alone: its proof is not part
        # of what it claims, and showing it only invites the reader to describe
        # the argument instead of the assertion. A definition is the opposite --
        # its body *is* its content.
        lean = n.statement if n.kind == "theorem" else join_body(n.statement, n.proof or "")
        res = rt.check(name=n.name, kind=n.kind, lean=lean, informal=n.informal,
                       helpers=n.meta.get("helpers", ""))
        mark = "ok  " if res.ok else "FLAG"
        if not res.ok:
            flagged += 1
        _p(
            f"{mark} {n.name}  [English {res.verdict}"
            f"{' VACUOUS' if res.vacuous else ''}, Lean {res.lean_verdict}"
            f"{', English ambiguous' if res.english_ambiguous else ''}]"
        )
        if not res.ok or args.verbose:
            _p("     claimed:     " + n.informal.strip())
            _p("     read back:   " + res.reading.strip())
            for issue in res.issues:
                _p(f"       - {issue}")
            if res.formalization:
                _p("     formalized independently from the English:")
                _p("       " + res.formalization.strip().replace("\n", "\n       "))
            for issue in res.lean_issues:
                _p(f"       - {issue}")
            for amb in res.ambiguities:
                _p(f"       ? the English left this open: {amb}")
            if res.lean_probe:
                _p(f"     Lean's probe: {res.lean_probe}")
        if args.write:
            meta = dict(n.meta)
            meta["roundtrip"] = res.to_meta()
            if not res.ok:
                meta["reviewed"] = False  # send it back through manager triage
            store.update(n.id, meta=meta)
        store.log("audit", "roundtrip", n.id, name=n.name, verdict=res.verdict)
    _p(f"\n{len(nodes)} checked, {flagged} flagged")
    return 1 if flagged else 0


# ---------------------------------------------------------------- interpret
def cmd_interpret(args, cfg: Config) -> int:
    """Explain proved theorems in words, grounded in what Lean saw.

    Lean verified the proofs; this writes the reading aid that lets someone who
    does not read Lean follow them. Stored explanations are keyed to the source
    they explain, so one is regenerated only when asked (`--all`) or when the
    proof has changed underneath it.
    """
    if args.week is not None or args.month is not None:
        return cmd_weekly(args, cfg)
    store = Store(cfg.db_path)
    if args.name:
        names = [x for x in args.name.split(",") if x]
        nodes = [n for n in map(store.by_name, names) if n]
        if len(nodes) < len(names):
            missing = set(names) - {n.name for n in nodes}
            _p(f"no node named {', '.join(sorted(missing))}")
            return 1
    else:
        nodes = store.nodes(
            status=["proved"],
            topic=args.topic,
            domains=_domains(args.domain, cfg),
            limit=args.limit,
        )
    nodes = [n for n in nodes if interpretable(n)]
    if not nodes:
        _p("nothing to explain: only proved theorems have an argument to explain")
        return 0
    todo = [n for n in nodes if args.all or Interpretation.of(n) is None]
    todo_ids = {n.id for n in todo}

    env = None
    if todo and not args.no_lean:
        env = KnowledgeBase.open(cfg, store).env
        _p(
            "warming the Lean environment, so the explanation can be grounded in "
            "Lean's goal states (~90s; --no-lean skips this)..."
        )
        env.ensure_ready()
    interp = (
        Interpreter(cfg, make_llm(cfg, log=_p), store, env=env, language=args.lang, log=_p)
        if todo
        else None
    )

    docs: list[str] = []
    flagged = 0
    for n in nodes:
        if n.id in todo_ids:
            it = interp.explain(n)
            fresh = True
        else:
            it = Interpretation.of(n)
            fresh = False
        if not it.ok:
            flagged += 1
        mark = "ok  " if it.ok else "FLAG"
        how = "fresh" if fresh else "stored"
        _p(f"{mark} {n.name}  [{how}, grounded in {it.grounding}, {len(it.steps)} step(s)]")
        for issue in it.issues:
            _p(f"       - {issue}")
        doc = "\n".join(
            [f"## `{n.name}`", "", n.informal.strip(), "", it.to_markdown(n.source())]
        )
        docs.append(doc)
        if args.verbose or (args.name and len(nodes) == 1):
            _p("")
            _p(doc)
        if fresh and args.write:
            # Read again: a long run must not write back the meta it started from
            # over what the lanes have changed since.
            meta = dict((store.get(n.id) or n).meta)
            meta["interpretation"] = it.to_meta()
            store.update(n.id, meta=meta)
            # Lean's goal states at each tactic, for the site's proof stepper.
            save_trace(store, n, interp)
        if fresh:
            store.log(
                "interpret", "interpretation", n.id, name=n.name, ok=it.ok,
                grounding=it.grounding,
            )
    if env is not None:
        env.shutdown()
    if args.out:
        out = Path(args.out)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text("# Proofs, explained\n\n" + "\n\n".join(docs))
        _p(f"wrote {out}")
    if todo and not args.write:
        _p("(not stored: pass --write to keep these explanations)")
    _p(f"\n{len(nodes)} explained, {flagged} flagged")
    return 1 if flagged else 0


def cmd_trace(args, cfg: Config) -> int:
    """Take Lean's per-tactic goal states for proved theorems that have none
    (see aftd/tracing.py). No model is called."""
    from . import tracing

    store = Store(cfg.db_path)
    try:
        todo, skipped = tracing.select(
            store,
            args.names,
            redo=args.all,
            retry_failed=args.retry_failed,
            domains=_domains(args.domain, cfg) if args.domain else None,
            limit=args.limit,
        )
    except ValueError as e:
        _p(str(e))
        return 1
    finally:
        store.close()
    _p(f"{len(todo)} theorem(s) to trace; {skipped} already have a trace of "
       f"their current source")
    if not todo or args.dry_run:
        for n in todo[:50]:
            _p(f"  {n.name}")
        return 0
    res = tracing.run(cfg, todo, env_mode=args.env, workers=args.workers or cfg.explain_workers,
                      log=_p)
    res.skipped = skipped
    _p("")
    _p(res.summary())
    return 0


def cmd_weekly(args, cfg: Config) -> int:
    """The week's (or, with --month, the month's) report: what Lean accepted,
    which questions that settled, what is still open. `--write` publishes it
    (its page on the site and a News item); without it the report is only
    printed."""
    from .agents import weekly

    period = "month" if args.month is not None else "week"
    try:
        start = (weekly.parse_month(args.month) if period == "month"
                 else weekly.parse_week(args.week))
    except ValueError as e:
        _p(str(e))
        return 1
    store = Store(cfg.db_path)
    m = weekly.gather(store, weekly.load_news(cfg.root), start, period=period)
    st = m.stats()
    _p(f"{m.week}: {st['theorems']} theorem(s) from {st['sources']} paper(s), "
       f"{st['announcements']} announcement(s), {st['open']} open"
       + (f" ({period} not over)" if m.partial else ""))
    if not m.theorems:
        _p(f"nothing was proved that {period}: no report")
        return 0
    rep = weekly.WeeklyReporter(cfg, make_llm(cfg, log=_p), store,
                                language=args.lang, log=_p).write(m)
    doc = rep.to_markdown()
    _p("")
    _p(doc)
    if args.out:
        out = Path(args.out)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(doc)
        _p(f"wrote {out}")
    store.log("weekly", "weekly_report", None, week=rep.week, ok=rep.ok,
              rounds=rep.rounds, issues=rep.issues)
    if not rep.ok:
        _p(f"FLAG: {len(rep.issues)} unresolved check(s); not published")
        return 1
    if args.write:
        for path in weekly.save(cfg.root, rep):
            _p(f"wrote {path.relative_to(cfg.root)}")
    else:
        _p("(not published: pass --write to put it on the site and in the News)")
    return 0


# ------------------------------------------------------------------- rename
def cmd_rename(args, cfg: Config) -> int:
    """Correct a node's name, re-verifying it in Lean under the new one."""
    store = Store(cfg.db_path)
    kb = KnowledgeBase.open(cfg, store, log=_p)
    env = kb.env
    node = store.by_name(args.old)
    if node is None:
        _p(f"no node named {args.old}")
        return 1
    _p("warming the Lean environment (the rename is re-verified, ~90s)...")
    env.ensure_ready()
    res = kb.rename(
        node,
        args.new,
        statement=_read_arg(args.statement),
        proof=_read_arg(args.proof),
        informal=args.informal or "",
        doc=args.doc or "",
        reason=args.reason or "",
        agent="cli",
    )
    if not res.ok:
        _p(f"REFUSED: {res.reason}")
        env.shutdown()
        return 1
    _p(f"{args.old} -> {res.node.name}  [{res.node.status}, re-verified]")
    env.shutdown()
    return 0


def _question_refusal(it: dict, meta: dict, store: Store) -> str:
    """An original question names its pattern, and what it cites as evidence was computed.

    Writes the cited experiment ids into `meta`. Only for the theorems that
    must name a baseline and an axis (an original one not tied to a list entry).
    """
    ids = it.get("evidence_ids") or []
    if not isinstance(ids, list) or not all(isinstance(x, int) for x in ids):
        return "`evidence_ids` is a list of the experiment ids `aftd compute` printed"
    for aid in ids:
        row = store.conn.execute("SELECT kind, outcome FROM attempts WHERE id=?", (aid,)).fetchone()
        if row is None or row[0] != "experiment":
            return f"`evidence_ids`: {aid} is not a recorded experiment"
    if ids:
        meta["evidence_ids"] = ids
    pattern = meta.get("pattern", "")
    if pattern and pattern not in PATTERNS:
        return f"`pattern` {pattern!r} is not one of {', '.join(PATTERNS)}"
    probe = dict(meta)
    if it.get("open_problem"):
        probe["open_problem_id"] = it["open_problem"]
    if needs_axis(it.get("kind", "theorem"), probe) and not pattern:
        return ("an original question names the `pattern` it follows "
                f"({', '.join(PATTERNS)}; see .claude/skills/pose-research-questions)")
    return ""


def cmd_compute(args, cfg: Config) -> int:
    """Run a Python script in the agents' sandbox and record it in memory as an experiment.

    The same sandbox and libraries as the agents' `compute` tool (SymPy, NumPy/SciPy,
    NetworkX, nauty's geng, PySAT, Z3, OR-Tools, PARI; with --sage, SageMath:
    exact spectra, polynomial rings, groups, designs), so what the operator
    computed is kept first-hand like theirs, and an `aftd add` spec can cite the
    printed id in `evidence_ids`.
    """
    from .kb.memory import Memory
    from .sandbox import Engine, _clip, engine, run_python

    def read_script() -> str | None:
        try:
            code = Path(args.script).read_text()
        except (OSError, UnicodeError) as exc:
            _p(f"cannot read compute script {args.script}: {exc}")
            return None
        names = [n.strip() for n in (getattr(args, "use", "") or "").split(",") if n.strip()]
        if names:
            from .kb.tools import prelude
            try:
                code = prelude(cfg, names, about=args.about or "", agent=args.agent) + code
            except ValueError as exc:
                _p(f"cannot compute: {exc}")
                return None
        return code

    if getattr(args, "long", 0):
        # Queued, not run here: the scheduler starts it (kb/jobs.py).
        from .kb.jobs import Jobs
        if cfg.long_compute_parallel <= 0:
            _p("long computations are off (`long_compute_parallel` is 0)")
            return 1
        code = read_script()
        if code is None:
            return 1
        hours = min(args.long, cfg.long_compute_max_hours)
        job = Jobs(Store(cfg.db_path)).queue(
            code=code, question=args.question, hours=hours,
            threads=min(args.threads or cfg.long_compute_threads, cfg.long_compute_threads),
            about=args.about or "", agent=args.agent, sage=bool(getattr(args, "sage", False)),
            topic=args.topic or "", channel=args.channel,
            **({"thread": args.thread.upper()} if getattr(args, "thread", "") else {}))
        _p(f"queued as {job.ref} ({hours:g} h, {job.threads} threads): it starts within ten "
           f"minutes and is recorded as an experiment when it ends; "
           f"`aftd jobs show {job.ref}`, `aftd jobs list --about {args.about or 'NAME'}`")
        return 0
    eng = engine(cfg, "sage" if getattr(args, "sage", False) else "python", args.timeout)
    if not isinstance(eng, Engine):
        _p(f"cannot compute: {eng}")
        return 1
    code = read_script()
    if code is None:
        return 1
    res = run_python(code, python=eng.python, mem_mb=args.mem_mb or cfg.compute_mem_mb,
                     timeout=eng.timeout, threads=args.threads or cfg.compute_threads,
                     sage=eng.sage)
    out = res.report(limit=20000)
    print(out)
    if res.error:
        return 1
    mem = Memory(cfg, Store(cfg.db_path))
    aid = mem.record_attempt(
        kind="experiment", outcome="ok" if res.ok else "error", name=args.about or "",
        agent=args.agent, channel=args.channel, approach=args.question, elapsed=res.elapsed,
        meta={"language": eng.name, "code": code[:8000], "output": _clip(out, 7800),
              "topic": args.topic or "",
              **({"thread": args.thread.upper()} if getattr(args, "thread", "") else {})},
    )
    _p(f"recorded as experiment {aid}")
    return 0 if res.ok else 1


def cmd_jobs(args, cfg: Config) -> int:
    """Long computations (kb/jobs.py)."""
    from .kb import jobs as jb
    # Codex tool calls can run in a private PID namespace whose detached
    # children do not survive the call. Let the external scheduler reap
    # and launch jobs in the host namespace instead.
    if args.action == "run" and (os.environ.get("CODEX_THREAD_ID") or
                                 os.environ.get("CODEX_SESSION_ID")):
        _p("Queued jobs are started by the external scheduler; no jobs changed.")
        return 0
    store = Store(cfg.db_path)
    if args.action == "run":
        for ref in jb.run_due(cfg, store):
            _p(f"started {ref}")
        return 0
    if args.action == "exec":
        j = jb.execute(cfg, store, args.ref)
        _p(j.one_line() if j else f"no job {args.ref}")
        return 0 if j and j.status == "done" else 1
    if args.action == "show":
        j = jb.Jobs(store).get(args.ref)
        if j is None:
            _p(f"no job {args.ref}")
            return 1
        _p(j.one_line())
        if j.meta.get("error"):
            _p(f"error: {j.meta['error']}")
        if j.meta.get("tail"):
            _p("output (end):\n" + j.meta["tail"])
        return 0
    rows = jb.Jobs(store).all(about=args.about)
    for j in rows[-40:]:
        _p(j.one_line())
    _p(f"({len(rows)} job(s))")
    return 0


def cmd_candidates(args, cfg: Config) -> int:
    """The agents' questions waiting for review: adopt one into the open-problem
    list, or drop it with why."""
    from .kb.candidates import Candidates

    if args.action == "sources":
        from .kb.question_sources import text
        _p(text(Store(cfg.db_path), cfg))
        return 0
    if args.action == "outcomes":
        from .agents.blog import all_posts
        from .kb import outcomes as oc
        store = Store(cfg.db_path)
        if args.write:
            path = oc.write(cfg, store, all_posts(cfg), day=time.strftime("%Y-%m-%d"))
            _p(f"wrote {path}")
        else:
            _p(oc.report(oc.outcomes(store, all_posts(cfg)), day=time.strftime("%Y-%m-%d")))
        return 0
    if args.action == "pitch":
        from .pitch import pitch

        if not args.ref:
            _p("give the pitch file: aftd candidates pitch pitch.json")
            return 1
        try:
            data = json.loads(Path(args.ref).read_text())
        except (OSError, ValueError) as e:
            _p(f"cannot read {args.ref}: {e}")
            return 1
        items = data if isinstance(data, list) else [data]
        n = pitch(cfg, items, by=args.by, log=_p)
        _p(f"{n} of {len(items)} passed the Referee")
        return 0
    cands = Candidates(Store(cfg.db_path))
    if args.action == "list":
        items = cands.all(status=None if args.all else "pending")
        for c in items:
            _p(c.one_line() + ("" if c.status == "pending" else f"  [{c.status}: {c.note}]"))
            if args.verbose:
                m = c.meta
                for k in ("baseline", "axis", "delta", "rationale", "evidence"):
                    if m.get(k):
                        _p(f"    {k}: {m[k]}")
                if (m.get("review") or {}).get("comment"):
                    _p(f"    referee: {m['review']['comment']}")
        _p(f"({len(items)} candidate(s))")
        return 0
    c = cands.get(args.ref)
    if c is None or c.status != "pending":
        _p(f"no pending candidate {args.ref}")
        return 1
    if args.action == "adopt":
        p = cands.adopt(c, by="claude", interest=args.interest, tractability=args.tractability)
        _p(f"{c.ref} adopted as {p.ref}: it waits in the stating queue")
        _close_inbox(cands.store, "review_question", c.ref, f"adopted as {p.ref}")
        return 0
    if not args.why.strip():
        _p("say why with --why")
        return 1
    cands.drop(c, args.why)
    _p(f"{c.ref} dropped")
    _close_inbox(cands.store, "review_question", c.ref, f"dropped: {args.why}")
    return 0


def _close_inbox(store, kind: str, ref: str, note: str) -> None:
    """A decision taken closes the inbox item that asked for it."""
    from .kb.inbox import Inbox

    inbox = Inbox(store)
    if (it := inbox.pending(kind, ref)) is not None:
        inbox.close(it, "done", note)
        _p(f"  {it.tag} closed")


def cmd_literature_audit(args, cfg: Config) -> int:
    """The literature audit counted from the records (kb/lit_audit.py)."""
    from .kb import lit_audit
    store = Store(cfg.db_path)
    if args.write:
        _p(f"wrote {lit_audit.write(cfg, store)}")
    else:
        _p(lit_audit.report(store, time.strftime("%Y-%m-%d")))
    return 0


def cmd_reuse(args, cfg: Config) -> int:
    """Try each theorem proved in the last `--hours` on the statements still
    to prove that read most like it (kb/knowledge_base.py `reuse_sweep`)."""
    store = Store(cfg.db_path)
    kb = KnowledgeBase.open(cfg, store, log=lambda m: _p("   " + m))
    kb.env.ensure_ready()
    t0 = time.time()
    hits = kb.reuse_sweep(time.time() - args.hours * 3600, max_tries=args.max_tries)
    for name, lemma in hits:
        _p(f"proved {name} by {lemma}")
    _p(f"reuse sweep: {len(hits)} proved, {time.time() - t0:.0f} s")
    return 0


def cmd_screen(args, cfg: Config) -> int:
    """Screening the open problems (aftd/kb/screen.py)."""
    from .kb import screen
    store = Store(cfg.db_path)
    if args.action == "run":
        i, _, k = (args.shard or "0/1").partition("/")
        done = screen.run(store, cfg, limit=args.limit, shard=(int(i), int(k or 1)),
                          ids=args.ids or None, log=_p)
        _p(f"{len(done)} screened")
        for ref in screen.promote(store, cfg, log=_p):
            _p(f"handed up: {ref}")
        return 0
    if args.action == "promote":
        for ref in screen.promote(store, cfg, log=_p):
            _p(f"handed up: {ref}")
        return 0
    _p(screen.report(store, cfg, all_=args.all))
    return 0


def cmd_improve(args, cfg: Config) -> int:
    """The improver (aftd/improve.py): the steps scripts/improve.sh runs."""
    from . import improve as im
    a, rest = args.action, args.args
    cur = im.prover_policy(cfg)
    if a == "hash":
        print(im.phash(cur))
    elif a == "current":
        print(cur, end="")
    elif a == "tag":
        print(im.tag_for(cfg, im.phash(cur), rest[0] if rest else "dev"))
    elif a == "complete":
        return 0 if rest and im.complete(cfg, rest[0]) else 1
    elif a == "register":
        im.register(cfg, im.phash(cur), rest[0], rest[1])
    elif a == "check":
        why = im.check_candidate(cfg, Path(rest[0]).read_text(encoding="utf-8"))
        _p(why or "ok")
        return 1 if why else 0
    elif a == "verdict":
        ok, why = im.verdict(cfg, rest[1], rest[2], rest[0])
        _p(why)
        return 0 if ok else 1
    elif a == "promote":
        im.promote(cfg, Path(rest[0]), " ".join(rest[1:]) or "benched")
        _p(f"promoted {rest[0]} -> {im.POLICY}")
    elif a == "log":
        im.log(cfg, " ".join(rest))
    else:
        p = Path(cfg.root) / im.IMPROVE / "log.md"
        _p(f"current prover policy {im.phash(cur)} "
           f"({'promoted' if (Path(cfg.root) / im.POLICY).is_file() else 'PROVER_SYSTEM'}); "
           f"runs: {json.dumps(im.runs(cfg))}")
        if p.is_file():
            _p(p.read_text(encoding="utf-8").rstrip())
    return 0


def cmd_followup(args, cfg: Config) -> int:
    """Research compounding (kb/followup.py)."""
    from .kb import followup as fu
    if args.action == "next":
        r = fu.next_due(cfg)
        if r is None:
            return 1
        if args.mark:
            fu.mark_started(cfg, r["slug"])
        print(r["slug"])
        return 0
    if args.action == "index":
        _p(str(fu.write_index(cfg).relative_to(cfg.root)))
        return 0
    for r in fu.results(cfg):
        st = "note written" if fu.done(cfg, r["slug"]) else "no note yet"
        _p(f"{r['date']}  {r['tier']:<6} {r['slug']}  {st}  {r['title'][:70]}")
    rows = fu.followup_picks(cfg)
    if rows:
        _p(f"\n{len(rows)} follow-up goal(s):")
        for r in rows:
            _p(f"  [{r['from_tier']}] rank {r.get('rank', '?')} {r['name']}  ({r['_src']})")
    return 0


def cmd_tools(args, cfg: Config) -> int:
    """The agents' own tool library (kb/tools.py)."""
    from .kb import tools as tl
    if args.action == "add":
        try:
            path = tl.add(cfg, Path(args.file or ""), name=args.name_as or "", by=args.by)
        except ValueError as e:
            _p(f"not added: {e}")
            return 1
        _p(f"added {path.relative_to(cfg.root)}: `aftd compute SCRIPT --use {path.stem}` "
           "puts its functions in front of SCRIPT")
        return 0
    if args.action == "show":
        p = tl.path(cfg, args.name or "")
        if not p.is_file():
            _p(f"no tool {args.name!r}: `aftd tools list`")
            return 1
        print(p.read_text(encoding="utf-8"))
        return 0
    _p(tl.listing(cfg))
    return 0


def cmd_campaign(args, cfg: Config) -> int:
    from .kb.campaign import adopt, adoptable, goal_blocked, picks, report, write_postmortems
    store = Store(cfg.db_path)
    if args.action == "adopt":
        src, rows = picks(cfg)
        for r in rows:
            why = goal_blocked(store.by_name(r["name"]))
            if why:
                print(f"{src.name}: {r['name']} cannot be a goal ({why})")
        started = adopt(store, cfg)
        for name in started:
            print(f"started {name}")
        if not started:
            from .kb.campaign import worked
            print("nothing started: " + (
                "campaign_autostart is off" if not cfg.campaign_autostart
                else f"{cfg.campaign_slots} campaign(s) are worked (campaign_slots)"
                if len(worked(store, cfg)) >= cfg.campaign_slots
                else "no pick left to start: the next pick session writes them"))
        return 0
    if args.action == "postmortem":
        for path in write_postmortems(store, cfg):
            print(f"wrote {path}")
        return 0
    print(report(store, cfg))
    return 0


def cmd_inbox(args, cfg: Config) -> int:
    """Claude Code's inbox (aftd/kb/inbox.py): what the agents handed up, the
    blog posts to review and the day's research. `next` takes the first item;
    close it with `done`, `return` (with why) or `thread` (worked on in RT-n);
    `release` puts back one taken and not worked, `reopen` one returned unworked;
    `assign --agent` leaves an open one to that agent alone."""
    from .kb.inbox import Inbox, resolution

    store = Store(cfg.db_path)
    inbox = Inbox(store)
    if args.action == "list":
        items = inbox.items()
        for it in items:
            _p(it.card() if args.verbose else it.one_line())
        _p(f"({len(items)} item(s) waiting)")
        return 0
    if args.action == "stats":
        from .kb.inbox import stats
        rows = stats(store, time.time() - args.days * 86400, cfg.log_dir)
        _p(f"Items closed by the frontier sessions, last {args.days:g} day(s):")
        _p(f"  {'who':12} {'model':16} {'kind':16} done ret thr untried  median min")
        for r in rows:
            _p(f"  {r['by']:12} {r['model']:16} {r['kind']:16} {r['done']:4} {r['returned']:3} "
               f"{r['threaded']:3} {r['untried']:7}  {r['median_minutes']:10}")
        return 0
    if args.action == "deepen":
        from .kb.inbox import deep_fill
        added = deep_fill(store, cfg)
        _p("\n".join(f"deep: {n}" for n in added) or "deep queue full or nothing to add")
        return 0
    if args.action == "due":
        from .kb.inbox import session_due
        inbox.close_settled()
        why = session_due(inbox, cfg, busy=args.busy, agent=args.agent)
        _p(why or "no session due")
        return 0 if why else 1
    if args.action == "next":
        # Out of the agent's hours a session is for the urgent items only.
        from .kb.inbox import agent_hours, campaign_fill, in_hours, works_deep
        if works_deep(args.agent, cfg):
            # A campaign's next item, before it chooses: a session that closed
            # one mid-way took a plain deep item instead (2026-11-18, IN-962).
            from .kb.campaign import adopt
            adopt(store, cfg)
            campaign_fill(store, cfg, inbox)
        it = inbox.next(by=args.by, urgent_only=args.urgent
                        or not in_hours(agent_hours(cfg, args.agent)), agent=args.agent,
                        cfg=cfg)
        if it is None:
            _p("nothing waiting" + (" that is urgent" if args.urgent else ""))
            return 1
        _p(it.card())
        if it.kind == "state":
            _p(_entry_card(store, it.ref))
        _p(HOW_TO.get(it.kind, ""))
        return 0
    it = inbox.get(args.ident)
    if it is None:
        _p(f"no item {args.ident}")
        return 1
    if args.action == "show":
        _p(it.card() + f"\n  status: {it.status}"
           + (f" (for {it.meta['only']} alone)" if it.meta.get("only") else ""))
        return 0
    if args.action == "assign":
        from .kb.inbox import takes
        if it.status != "open":
            _p(f"{it.tag} is {it.status}: `assign` is for one open")
            return 1
        it.meta.pop("only", None)
        if not takes(args.agent, it):  # by kind: an assigned one it takes whatever the config
            _p(f"{args.agent} does not take `{it.kind}` items")
            return 1
        inbox.assign(it, args.agent)
        _p(f"{it.tag} is for {args.agent} alone now")
        return 0
    session = os.environ.get("AFTD_SESSION_TAG", "")
    holder = it.meta.get("holder", "")
    if it.status == "taken" and session and holder and holder != session:
        _p(f"{it.tag} is held by another session; leave its claim in place")
        return 1
    note = (args.note or "").strip()
    if args.action in ("release", "reopen"):
        # Not worked: back in the queue for the next session, not to the agents.
        if it.status != ("taken" if args.action == "release" else "returned"):
            _p(f"{it.tag} is {it.status}: `{args.action}` is for one "
               + ("taken" if args.action == "release" else "returned"))
            return 1
        if it.kind == "prove" and (n := store.by_name(it.ref)) is not None and n.status != "proved":
            store.update(n.id, meta={k: v for k, v in dict(n.meta, assigned_prover="claude").items()
                                     if k != "returned"})
        inbox.reopen(it, f"Claude Code (not worked): {note}" if note else "")
        _p(f"{it.tag} open again")
        return 0
    if it.status not in ("open", "taken"):
        _p(f"{it.tag} is {it.status} already")
        return 1
    if not note:
        _p("say what was done, or why it goes back, with --note")
        return 1
    if args.action == "thread":
        # Worked in a research thread from here on: not settled, not returned.
        import re
        if not re.search(r"\bRT-\d+\b", note):
            _p("name the thread (RT-n) in --note")
            return 1
        inbox.close(it, "threaded", note)
        _p(f"{it.tag} goes on in its thread")
        return 0
    if args.action == "done":
        # Done means settled. A statement still unproved -- parked or kept as
        # out of reach -- is returned, so memory keeps it open and the day's
        # list shows it.
        if it.kind in ("prove", "deep") and (n := store.by_name(it.ref)) is not None \
                and not resolution(store, it.kind, it.ref):
            _p(f"{it.ref} is {n.status}, not proved: `aftd inbox return {it.tag} --note ...` "
               "with what you learned")
            return 1
        inbox.close(it, "done", note)
        _p(f"{it.tag} done")
        return 0
    # return: back to whoever had it, with why.
    if it.kind in ("review_post", "review_question"):
        _p("a review ends in a decision: `aftd blog approve|drop`, `aftd candidates adopt|drop`")
        return 1
    # A statement goes back to the agents only after a try (the user, 2026-11-02:
    # 8 items returned in 20-35 s each, nothing tried, lost for the 14-day retry).
    from .kb.inbox import attempts_since
    if it.kind in ("prove", "deep") and it.taken_at and not attempts_since(store, it.taken_at):
        _p(f"nothing tried on {it.tag} yet: before returning it, submit a proof attempt "
           "(`aftd add`), run a computation that bears on it (`aftd compute`), or retire a "
           "misstated statement (`aftd retire`). Not worked on: `aftd inbox release "
           f"{it.tag} --note ...` puts it back for the next session.")
        return 1
    if it.kind == "prove" and (n := store.by_name(it.ref)) is not None and n.status != "proved":
        store.update(n.id, status="stated" if n.status == "stuck" else n.status,
                     meta=dict(n.meta, assigned_prover="agents", returned=note[:300]))
    if it.kind == "state":
        from .kb.open_problems import OpenProblems
        from .kb.paper_results import PaperResults
        if it.ref.startswith("PR-"):
            r = PaperResults(store).get(it.ref)
            if r is not None:
                PaperResults(store).update_meta(r.id, unformalizable=True,
                                                declined_on=f"Claude Code: {note[:200]}")
        else:
            p = OpenProblems(store).get(it.ref)
            if p is not None:
                OpenProblems(store).update_meta(p.id, unformalizable=True,
                                                declined_on=f"Claude Code: {note[:200]}")
    inbox.close(it, "returned", note)
    _p(f"{it.tag} returned")
    return 0


def _entry_card(store, ref: str) -> str:
    """A list entry or paper result in full, with its paper in the corpus."""
    from .kb.open_problems import OpenProblems
    from .kb.paper_results import PaperResults

    if ref.startswith("PR-"):
        r = PaperResults(store).get(ref)
        if r is None:
            return ""
        return "\n".join(x for x in (
            r.one_line(), f"  statement: {r.statement}", r.quote and f"  quote: {r.quote}",
            r.proof_sketch and f"  sketch: {r.proof_sketch}",
            r.formalization and f"  formalization: {r.formalization}") if x)
    p = OpenProblems(store).get(ref)
    return "" if p is None else f"{p.one_line()}\n  statement: {p.statement}\n  rationale: {p.rationale}"


# What to do with an item of each kind; the rules are in the files named.
HOW_TO = {
    "deep": "A deep session on an open problem's main statement: scripts/codex_deep.md. Then "
            "`aftd inbox done IN-n --note ...` (proved or refuted), or `return` it with what "
            "you found (it stays parked; the next deep session starts from your note).",
    "review_post": "Review the post: scripts/daily_claude_blog.md. End with `aftd blog approve "
                   "SLUG` or `aftd blog drop SLUG --why ...` (either closes the item).",
    "state": "State the entry in Lean: scripts/daily_claude_state.md, for this one entry. "
             "Then `aftd inbox done IN-n --note ...`, or `return` it with why (it is then "
             "left for a person).",
    "prove": "Prove it: scripts/daily_claude_prove.md, for this one statement. Then `aftd "
             "inbox done IN-n --note ...` (proved, refuted or retired), or `return` it with "
             "why (back to the agents).",
    "review_question": "Review the candidate: `aftd candidates list -v`, rules in "
                       "scripts/daily_claude_pose.md. End with `aftd candidates adopt|drop` "
                       "(either closes the item).",
    "thread": "One session on this research thread: scripts/daily_claude_threads.md. Then "
              "`aftd inbox done IN-n --note ...`.",
    "pose": "Pose the day's questions: scripts/daily_claude_pose.md. Then `aftd inbox done "
            "IN-n --note ...`.",
    "publish": "The site's publish failed: repair it by the `publish` rule of "
               "scripts/claude_inbox.md, publish, then `aftd inbox done IN-n --note "
               "<commits>`.",
}


def _top_check(cfg: Config, store, post, args) -> bool:
    """Codex rating a result `top`, under `claude_checks_only`: the post is left
    as it is and its review goes to Claude Code, who confirms the tier, lowers
    it or drops the post. True when it was handed on."""
    from .kb.inbox import Inbox

    tier = (args.tier or (post.tier if args.action == "approve" else "")).strip().lower()
    if not (cfg.claude_checks_only and "claude" in cfg.cc_agents and tier == "top"
            and os.environ.get("AFTD_AGENT") == "codex" and post.status in ("draft", "approved")):
        return False
    if post.status == "approved" and post.tier == "top":
        return False
    inbox = Inbox(store)
    why = "Codex rates it top; nothing is rated top before this check"
    said = "Codex's reason: " + (args.tier_why or post.tier_why or "none given")
    it = inbox.pending("review_post", post.slug)
    if it is None:
        it = inbox.add("review_post", post.slug, title=post.title, urgent=True, why=why,
                       tried=said, from_agent="codex")
    else:
        inbox.reopen(it, said)
    inbox.assign(it, "claude")
    _p(f"{post.slug}: a top result is checked by Claude Code first; {it.tag} is with it now. "
       "Your part is done: take the next item.")
    return True


def cmd_blog(args, cfg: Config) -> int:
    """The research blog's drafts: write them, read one, approve it onto the
    site or drop it with why (agents/blog.py); `publish` commits the approved
    ones and publishes the site; `tier` re-rates a post's results."""
    from .agents import blog
    from .kb.research import tier_rules

    store = Store(cfg.db_path)
    if args.action == "draft":
        from .llm import make_llm
        posts = blog.draft_all(cfg, store, make_llm(cfg, log=_p), days=args.days, log=_p)
        _p(f"({len(posts)} draft(s))")
        return 0
    if args.action == "list":
        posts = [p for p in blog.all_posts(cfg) if args.all or p.status == "draft"]
        for p in posts:
            flag = f"  [{len(p.issues)} issue(s)]" if p.issues else ""
            _p(f"{p.slug}  [{p.status}, tier {p.tier or '?'}]{flag}  {p.title}")
            if args.verbose:
                _p("    research-level because: " + "; ".join(p.research))
                _p(f"    tier {p.tier or '?'}: {p.tier_why}")
                _p("    " + " ".join(p.abstract.split()))
        _p(f"({len(posts)} post(s))")
        return 0
    if args.action == "publish":
        # By hand only: the approved posts go out with the day at 20:00
        # (daily.py commits them); this commits them and publishes now.
        from .daily import Daily
        d = Daily(cfg, log=_p)
        from .daily import NEWS_PATH
        d._commit([str(p.relative_to(cfg.root))
                   for p in sorted((cfg.root / blog.BLOG_DIR).glob("*.json"))] + [str(NEWS_PATH)],
                  "Research blog: the reviewed posts\n")
        d.publish_site()
        return 0 if d.report.published == "ok" else 1
    if args.action == "tweets":
        waiting = blog.tweets_waiting(cfg)
        for p in waiting:
            _p(f"{p.slug}  {p.title}")
            _p((blog.tweet_text(p) + "\n\npost it: " + blog.tweet_link(p)) if p.tweet else
               f"    no tweet yet: aftd blog tweet {p.slug} --tweet \"...\"")
            _p("")
        _p(f"({len(waiting)} tweet(s) waiting; `aftd blog tweeted SLUG` once posted)")
        return 0
    post = blog.load(cfg, args.slug)
    if post is None:
        _p(f"no post {args.slug}")
        return 1
    tweet = getattr(args, "tweet", "")
    if args.action == "tweeted":
        post.tweeted = args.why.strip() or time.strftime("%Y-%m-%d")
        blog.save_draft(cfg, post)
        _p(f"{post.slug}: off the list of tweets ({post.tweeted})")
        return 0
    if args.action == "tweet":
        try:
            blog.set_tweet(cfg, post, tweet)
        except ValueError as e:
            _p(f"not kept: {e}")
            return 1
        _p(f"{post.slug}: tweet kept; `aftd blog tweets` lists it")
        return 0
    if args.action == "show":
        _p(post.to_markdown())
        _p("research-level because: " + "; ".join(post.research))
        _p(f"tier (the drafter's): {post.tier or 'none'} -- {post.tier_why}")
        _p("tiers:\n" + tier_rules())
        for x in post.issues:
            _p(f"issue: {x}")
        _p(f"edit the prose in {blog.drafts_dir(cfg) / (post.slug + '.json')}")
        return 0
    if args.action in ("approve", "tier") and _top_check(cfg, store, post, args):
        return 0
    # Every top result is tweeted (the user, 2026-12-22): its text comes with the rating.
    if (args.action == "tier" or args.action == "approve" and post.status == "draft") \
            and (args.tier or post.tier) == "top" and (tweet or not post.tweet):
        if issues := blog.check_tweet(tweet):
            _p("a top result needs its tweet, --tweet \"...\" (rules: "
               "scripts/daily_claude_blog.md, or rate it lower): " + "; ".join(issues))
            return 1
        post.tweet = tweet.strip()
    if args.action == "tier":
        try:
            path = blog.set_tier(cfg, store, post, args.tier, args.tier_why)
        except ValueError as e:
            _p(f"not re-rated: {e}")
            return 1
        _p(f"{post.slug}: tier {post.tier}" + (f"; {path.relative_to(cfg.root)} rewritten, the "
                                               "next publish shows it" if path else ""))
        return 0
    # An approved post may still be dropped (taken off the site); nothing else
    # undoes a decision.
    if post.status != "draft" and not (args.action == "drop" and post.status == "approved"):
        _p(f"{post.slug} is {post.status} already")
        return 1
    if args.action == "approve":
        from .llm import make_llm
        try:
            path = blog.approve(cfg, store, post, by=args.by, log=_p,
                                tier=args.tier, tier_why=args.tier_why,
                                llm=make_llm(cfg, log=_p) if cfg.blog_chinese else None)
        except ValueError as e:
            _p(f"not approved: {e}")
            return 1
        _p(f"{post.slug} approved, tier {post.tier}"
           f"{', with its Chinese version' if post.zh else ''}: "
           f"{path.relative_to(cfg.root)}; the next publish shows it")
        _close_inbox(store, "review_post", post.slug, f"approved by {args.by}")
        return 0
    if not args.why.strip():
        _p("say why with --why")
        return 1
    names = blog.drop(cfg, post, args.why, store)
    from .daily import unmark_news
    news = unmark_news(cfg.root, post.date, names)
    _p(f"{post.slug} dropped; no longer research-level: {', '.join(names) or 'none'}"
       + ("; the News entry of " + post.date + " says so" if news else ""))
    _close_inbox(store, "review_post", post.slug, f"dropped: {args.why}")
    return 0


def cmd_check(args, cfg: Config) -> int:
    """The consistency checks (aftd/checks.py): what ran and left nothing
    behind. Exit 1 when one finds something; `--write` also writes
    logs/checks-<day>.md (the scheduler's hourly run)."""
    from . import checks
    from .daemon import window_day

    store = Store(cfg.db_path)
    if args.write:
        day = os.environ.get("AFTD_DAY") or window_day(time.time(), cfg.daemon_publish)
        out, findings = checks.write(cfg, store, day)
        _p(f"{len(findings)} problem(s), written to {out}")
    else:
        findings = checks.run(cfg, store)
    _p("\n".join(checks.report(findings)).rstrip())
    return 1 if findings else 0


def cmd_bundles(args, cfg: Config) -> int:
    """The REPL's preload bundles (aftd/lean/bundles.py). `build` seals the
    proved nodes old enough into new bundles (the scheduler's hourly job);
    `status` says how much of the knowledge base they hold."""
    from .lean.env import LeanEnv

    store = Store(cfg.db_path)
    cfg.repl_bundles = True  # this command is for the bundles, on or off for the REPLs
    env = LeanEnv(cfg, committed_log=lambda: [], domain_of=store.domain_of_node, log=_p)
    if args.action == "build":
        _p(env.build_bundles(store, max_bundles=args.max))
        return 0
    b = env.bundles
    chain = b.read_chain()
    log = [(n.id, n.source()) for n in store.proved_in_order()]
    k, pos = b.valid_prefix(log, chain)
    _p(f"{len(chain['bundles'])} bundles in {b.dir}; the first {k} hold {pos} of {len(log)} proved nodes"
       + (f"; stuck at {chain['stuck']['node'][0]}" if chain.get("stuck") else ""))
    return 0


def cmd_bench(args, cfg: Config) -> int:
    """The prover benchmark (aftd/bench.py): `freeze` picks the items from the
    live database, `run` replays a split on a copy of it, `report` compares runs."""
    from . import bench

    if args.action == "freeze":
        out = bench.suite_path(cfg, args.suite)
        s = bench.freeze(Path(args.db or cfg.db_path), out, easy=args.easy, hard=args.hard,
                         op=args.op, seed=args.seed)
        n = {}
        for it in s["items"]:
            n[(it["stratum"], it["split"])] = n.get((it["stratum"], it["split"]), 0) + 1
        _p(f"{out}: {len(s['items'])} items {dict(sorted(n.items()))}; pool {s['pool']}, "
           f"skipped {s['skipped']}")
        return 0
    if args.action == "report":
        tags = args.tags or [args.tag]
        _p(bench.report([bench.run_dir(cfg, t) for t in tags if t]))
        return 0
    if args.provider == "deepseek":
        cfg.provider = "deepseek"
        cfg.prover.model = cfg.deepseek_model
    elif args.provider:
        cfg.provider = args.provider
    if args.model:
        cfg.prover.model = args.model
    if args.max_turns:
        cfg.prover_max_turns = args.max_turns
    tag = args.tag or time.strftime("%Y%m%d-%H%M") + f"-{cfg.prover.model}"
    s = bench.start(cfg, args.suite, split=args.split, tag=tag, workers=args.workers,
                    limit=args.limit, stratum=args.stratum, system_file=args.system,
                    keep_db=args.keep_db, log=_p)
    _p(bench.report([bench.run_dir(cfg, tag)]))
    return 0 if s.get("all") else 1


def cmd_research(args, cfg: Config) -> int:
    """The day's research-level results, with why each one is (the News leads
    with them), and the candidates: partial results and research threads'
    theorems no one has said are research-level. Mark one with
    `aftd add` and `{"name": ..., "advance": "what it adds beyond the literature"}`."""
    from .daily import Daily
    from .kb.research import candidates, problem_links, research_note

    store = Store(cfg.db_path)
    d = Daily(cfg, log=lambda m: None, day=args.day or os.environ.get("AFTD_DAY") or None)
    d.store = store
    d.load_day()
    nodes = d.made_today()
    links = problem_links(OpenProblems(store))
    research = [(n, research_note(n, links)) for n in nodes]
    research = [(n, why) for n, why in research if why]
    _p(f"{d.day}: {len(research)} research-level result(s) of {len(nodes)} proved")
    for n, why in research:
        # The News calls it research-level only once its blog post is approved.
        tier = f" [{n.meta['tier']} tier]" if n.meta.get("tier") else ""
        _p(f"  {n.name}{tier}{'' if n.meta.get('blog_approved') else ' [blog post not approved yet]'}: {why}")
    rest = candidates(nodes, links)
    if rest:
        _p(f"candidates, no reason recorded ({len(rest)}):")
        for n in rest:
            ref = links.get(n.name, ("", "", ""))[0] or n.meta.get("thread", "")
            _p(f"  {n.name} [{ref}]: {' '.join(n.informal.split())[:160]}")
    return 0


def cmd_thread(args, cfg: Config) -> int:
    """Research threads: hard questions worked on across days (aftd/kb/threads.py).

    today      the threads whose turn it is today, each with its goal, journal,
               ladder, recorded attempts and experiments; free slots get the
               candidates a thread could be opened on
    list       the threads (--all: closed ones too)
    show RT-n  one thread in full
    candidates unproved questions a thread could be opened on
    open NAME  open a thread on a knowledge-base theorem (--why)
    log RT-n   one session's work: --tried, --found, --next. Progress is read
               from the knowledge base: a thread with no statement proved in
               `thread_stall_sessions` sessions in a row pauses itself
    pause | resume | close RT-n   with --why
    """
    import datetime as dt

    from .kb.memory import Memory
    from .kb.threads import Threads, brief

    store = Store(cfg.db_path)
    th = Threads(store, stall_sessions=cfg.thread_stall_sessions)
    day = os.environ.get("AFTD_DAY") or dt.date.today().isoformat()
    act, ident = args.action, args.ident
    try:
        if act in ("list", "today", "candidates"):
            for t, why in th.refresh(day=day):
                _p(f"{t.ref} closed: {why}")
        if act == "list":
            ts = th.all() if args.all else th.all(status=("active", "paused"))
            for t in ts:
                n = len([e for e in th.log(t.id) if e["kind"] == "session"])
                _p(f"{t.ref} [{t.status}] `{t.goal}` -- {n} session(s)"
                   + (f"; {t.status_note}" if t.status_note else "") + f"\n    {t.title}")
            if not ts:
                _p("no threads")
            return 0
        if act == "candidates":
            for n, why in th.candidates(limit=args.limit):
                _p(f"- `{n.name}` [{n.status}, {n.attempts} attempt(s)] {why}\n"
                   f"    {' '.join(n.informal.split())[:240]}")
            return 0
        if act == "today":
            mem = Memory(cfg, store)
            todays = th.today(cfg.thread_per_day, day=day)
            active = th.all(status="active")
            _p(f"# Research threads, {day}\n")
            _p(f"{len(active)} active of at most {cfg.thread_max_active}; today's turn: "
               + (", ".join(t.ref for t in todays) or "none") + "\n")
            for t in todays:
                _p("\n".join(brief(th, t, mem)))
            if len(active) < cfg.thread_max_active:
                _p(f"## Free slots: {cfg.thread_max_active - len(active)}. Candidates "
                   "(`aftd thread open NAME --why ...`)\n")
                for n, why in th.candidates(limit=args.limit):
                    _p(f"- `{n.name}` [{n.status}, {n.attempts} attempt(s)] {why}\n"
                       f"    {' '.join(n.informal.split())[:240]}")
            paused = th.all(status="paused")
            if paused:
                _p("\n## Paused (`aftd thread resume RT-n --why ...` when something changed)\n")
                for t in paused:
                    _p(f"- {t.ref} `{t.goal}`: {t.status_note}")
            return 0
        if act == "open":
            if len(th.all(status="active")) >= cfg.thread_max_active:
                _p(f"{cfg.thread_max_active} threads are active already: close or pause one first")
                return 1
            t = th.open(ident, why=args.why, title=args.title, agent=args.agent, day=day)
            _p(f"opened {t.ref} on `{t.goal}`")
            return 0
        t = th.get(ident)
        if t is None:
            _p(f"no thread {ident!r}")
            return 1
        if act == "show":
            _p("\n".join(brief(th, t, Memory(cfg, store), journal=1000)))
            return 0
        if act == "log":
            t, gained, what = th.record_session(t.id, tried=args.tried, found=args.found,
                                                next=args.next, agent=args.agent, day=day)
            _p(f"{t.ref}: session recorded; proved since the last session: "
               + (", ".join(gained) or "nothing"))
            if what:
                _p(f"{t.ref} {what}")
            return 0
        if act == "pause":
            th.pause(t.id, args.why, agent=args.agent, day=day)
        elif act == "resume":
            if len(th.all(status="active")) >= cfg.thread_max_active:
                _p(f"{cfg.thread_max_active} threads are active already: close or pause one first")
                return 1
            th.resume(t.id, args.why, agent=args.agent, day=day)
        elif act == "close":
            th.close(t.id, args.why, agent=args.agent, day=day)
        _p(f"{t.ref}: {th.get(t.id).status}")
        return 0
    except ValueError as e:
        _p(str(e))
        return 1


RETIRE_VERDICTS = {
    "false": "false_claimed", "vacuous": "vacuous", "ill_formed": "ill_formed",
    "duplicate": "duplicate_of", "unfaithful": "unfaithful", "out_of_reach": "out_of_reach",
}


def cmd_retire(args, cfg: Config) -> int:
    """Retire a statement and remember why, against the statement, not the name.

    An open problem's statement retired as out of reach is parked instead (it
    is open, not wrong). A statement refuted in Lean needs no retiring: adding
    the refutation records it as disproved.
    """
    store = Store(cfg.db_path)
    kb = KnowledgeBase.open(cfg, store, log=_p)
    node = store.by_name(args.name)
    if node is None:
        _p(f"no node named {args.name}")
        return 1
    if node.status in ("proved", "rejected"):
        _p(f"REFUSED: {node.name} is {node.status}")
        return 1
    if not args.reason.strip():
        _p("REFUSED: give the evidence in --reason")
        return 1
    verdict = RETIRE_VERDICTS[args.verdict]
    retired = kb.reject(node, args.reason.strip(), agent=args.agent, verdict=verdict)
    _p(f"{node.name}: {'retired' if retired else 'parked (an open problem)'}"
       f" [{args.verdict}]")
    return 0


def _read_arg(value: str | None) -> str:
    """Take the text literally, or from a file when prefixed with `@`.

    Lean signatures are multi-line and full of characters a shell will eat, so
    passing one as an argument is a good way to corrupt it silently.
    """
    if not value:
        return ""
    return Path(value[1:]).read_text() if value.startswith("@") else value


# ---------------------------------------------------------------------- main
def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        prog="aftd",
        description="Auto-formalize theoretical domains in Lean 4 + Mathlib",
    )
    ap.add_argument("--config", help="path to a JSON config file")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p = sub.add_parser("init", help="create the database and check the Lean setup")
    p.add_argument("--warm", action="store_true", help="also start the Lean REPL once")
    p.set_defaults(fn=cmd_init)

    p = sub.add_parser("run", help="run the three-agent loop")
    p.add_argument("-n", "--iterations", type=int)
    p.add_argument("-w", "--workers", type=int)
    p.add_argument("--cost", type=float, help="stop after this many USD")
    p.add_argument("--hours", type=float, help="stop after this many hours")
    p.add_argument(
        "--topic",
        help="pin the proposer to this topic for the whole run (the Manager cannot redirect it)",
    )
    p.add_argument(
        "--domain",
        help="comma-separated domains to work on, or 'all' "
        "(default: active_domains from the config)",
    )
    p.set_defaults(fn=cmd_run)

    p = sub.add_parser("status", help="counts, per-topic coverage, and each day's output")
    p.add_argument("--domain", help="comma-separated domains, or 'all'")
    p.add_argument("--days", type=int, default=0,
                   help="show only the last N days of the history (default: every day)")
    p.set_defaults(fn=cmd_status)

    p = sub.add_parser("domains", help="list the curriculum domains and their progress")
    p.add_argument(
        "-v",
        "--verbose",
        action="store_true",
        help="also list every topic in every domain",
    )
    p.set_defaults(fn=cmd_domains)

    p = sub.add_parser("nodes", help="list nodes")
    p.add_argument("--status", help="comma-separated, e.g. stated,stuck")
    p.add_argument("--topic")
    p.add_argument("--domain", help="comma-separated domains, or 'all'")
    p.add_argument("--limit", type=int, default=200)
    p.add_argument("-v", "--verbose", action="store_true")
    p.set_defaults(fn=cmd_nodes)

    p = sub.add_parser("show", help="show one node in full")
    p.add_argument("name")
    p.set_defaults(fn=cmd_show)

    p = sub.add_parser("events", help="recent agent activity")
    p.add_argument("-n", "--limit", type=int, default=40)
    p.add_argument("--width", type=int, default=160)
    p.set_defaults(fn=cmd_events)

    p = sub.add_parser("graph", help="export the DAG as Graphviz dot")
    p.add_argument("--out")
    p.add_argument("--hide-rejected", action="store_true")
    p.set_defaults(fn=cmd_graph)

    p = sub.add_parser("export", help="write a Markdown digest of proved results")
    p.add_argument("--out", default="export/knowledge-base.md")
    p.set_defaults(fn=cmd_export)

    p = sub.add_parser("papers", help="the literature corpus the Proposer reads")
    p.add_argument(
        "action",
        choices=["list", "refs", "add", "add-file"],
        help="list: what the corpus holds. refs: what the curriculum says to read. "
        "add: pull an arXiv paper. add-file: ingest a local file (.pdf needs "
        "pdftotext).",
    )
    p.add_argument("ident", nargs="?", default="", help="arXiv id, or a file path")
    p.add_argument("--topic", help="filter (list, refs) or tag (add)")
    p.add_argument("--domain", help="filter by domain (refs)")
    p.add_argument("--topics", default="", help="comma-separated topic tags")
    p.add_argument("--subdir", default="", help="corpus subdirectory to write into")
    p.add_argument("--slug", default="", help="filename stem (add-file)")
    p.add_argument("--title", default="", help="title (add-file)")
    p.add_argument("--authors", default="", help="authors (add-file)")
    p.add_argument("--source", default="", help="citation (add-file)")
    p.add_argument(
        "--abstract-only", action="store_true", help="skip the arXiv full text"
    )
    p.set_defaults(fn=cmd_papers)

    p = sub.add_parser(
        "audit",
        help="round-trip existing nodes: read the Lean back to English and compare",
    )
    p.add_argument("--name", help="one node, by name")
    p.add_argument("--topic")
    p.add_argument("--domain")
    p.add_argument("--limit", type=int, default=50)
    p.add_argument(
        "--all", action="store_true", help="re-check nodes that already passed"
    )
    p.add_argument("--write", action="store_true", help="record the verdict in meta")
    p.add_argument(
        "--lean",
        action="store_true",
        help="warm a Lean REPL and let Lean try to prove the two formalizations "
        "equivalent (slow to start, but its verdict is machine-checked)",
    )
    p.add_argument("-v", "--verbose", action="store_true")
    p.set_defaults(fn=cmd_audit)

    p = sub.add_parser(
        "interpret",
        help="explain proved theorems in words, next to the Lean that proves them",
    )
    p.add_argument("--name", help="one node by name, or several, comma-separated")
    p.add_argument("--topic")
    p.add_argument("--domain")
    p.add_argument("--limit", type=int, default=50)
    p.add_argument(
        "--all", action="store_true", help="regenerate explanations already stored"
    )
    p.add_argument("--write", action="store_true", help="store the explanations")
    p.add_argument(
        "--lang",
        help="language to write in (default: interpreter_language in the config)",
    )
    p.add_argument("--out", help="also write every explanation (or the weekly "
                   "report) to this Markdown file")
    p.add_argument(
        "--week", nargs="?", const="", metavar="WEEK",
        help="write the weekly report instead: what Lean accepted that week, in "
        "words. WEEK is 2026-W40 or a date in the week (default: the week that "
        "contains yesterday). --write publishes it to the site and the News",
    )
    p.add_argument(
        "--month", nargs="?", const="", metavar="MONTH",
        help="write the monthly report instead: the same over a calendar month. "
        "MONTH is 2026-10 or a date in the month (default: the month that contains "
        "yesterday)",
    )
    p.add_argument(
        "--no-lean",
        action="store_true",
        help="explain from the source alone, without Lean's goal states "
        "(starts instantly, but the model has to imagine each intermediate goal)",
    )
    p.add_argument("-v", "--verbose", action="store_true")
    p.set_defaults(fn=cmd_interpret)

    p = sub.add_parser(
        "trace",
        help="record Lean's goals before and after every tactic of proved "
        "theorems, for the site's proof stepper (Lean only, no model)",
    )
    p.add_argument("names", nargs="*", help="theorems to trace (default: every "
                   "proved theorem without a current trace)")
    p.add_argument("--missing", action="store_true",
                   help="only theorems without a trace of their current source "
                   "(the default; a resumed run skips what is done)")
    p.add_argument("--all", action="store_true", help="trace again even where a "
                   "current trace is stored")
    p.add_argument("--retry-failed", action="store_true",
                   help="also retry proofs that did not re-elaborate last time")
    p.add_argument("--domain", help="only these domains (comma-separated, or 'all')")
    p.add_argument("--limit", type=int, help="at most this many theorems")
    p.add_argument("--workers", type=int, default=0,
                   help="REPLs at once (default: explain_workers in the config); "
                   "each holds a full environment in memory")
    p.add_argument("--env", choices=["auto", "compiled", "closure"], default="auto",
                   help="compiled: `lake build AFTD` and import it; closure: replay "
                   "only what the theorems depend on; auto: compiled if it was built "
                   "here before (default)")
    p.add_argument("--dry-run", action="store_true", help="list what would be traced")
    p.set_defaults(fn=cmd_trace)

    p = sub.add_parser("rename", help="correct a node's name, re-verifying it in Lean")
    p.add_argument("old")
    p.add_argument("new")
    p.add_argument(
        "--statement", help="replacement signature; `@path` reads it from a file"
    )
    p.add_argument("--proof", help="replacement proof; `@path` reads it from a file")
    p.add_argument("--informal", help="replacement English statement")
    p.add_argument("--doc", help="replacement Lean docstring")
    p.add_argument("--reason", help="why the old name was wrong")
    p.set_defaults(fn=cmd_rename)

    p = sub.add_parser(
        "scout",
        help="read new papers (arXiv, proceedings) for open problems",
        description="One day's reading: harvest the configured arXiv categories and "
        "venues, screen the abstracts, read the promising papers in full and add "
        "their open problems to the list. With --arxiv, read those papers instead.",
    )
    p.add_argument("--since", help="YYYY-MM-DD (default: --days before --until)")
    p.add_argument("--until", help="YYYY-MM-DD (default: today)")
    p.add_argument("--days", type=int, help="look-back window in days")
    p.add_argument("--max-papers", type=int, help="full readings in this run")
    p.add_argument("--categories", help="comma-separated arXiv categories (override)")
    p.add_argument("--no-venues", action="store_true", help="skip the proceedings feeds")
    p.add_argument("--arxiv", nargs="+", help="read these papers, skip the feeds")
    p.add_argument("--dry-run", action="store_true", help="list unread papers only")
    p.set_defaults(fn=cmd_scout)

    p = sub.add_parser("live", help="what the agent is doing now, as JSON for the status page")
    p.add_argument("--out", default="", help="write here (default: print)")
    p.set_defaults(fn=cmd_live)

    p = sub.add_parser(
        "daemon",
        help="the agents proving all day, publishing at daemon_publish",
        description="run: the loop (foreground). ensure: start it in the background "
        "unless running or stopped (cron). status, stop (after the statement in hand; "
        "stays off), start, cores (the cores to pin Lean and Claude Code to).",
    )
    p.add_argument("action", choices=["run", "ensure", "status", "stop", "start", "cores"])
    p.add_argument("--lane", choices=["gemini", "main", "deepseek", "formalize", "scheduler",
                                       "proposing"],
                   default="gemini",
                   help="run: which lane (gemini, formerly main: proves with the configured "
                        "agents; deepseek: off-peak only; formalize: the list entries' "
                        "statements, nothing proved; scheduler: the day's clock, no model; "
                        "proposing: sessions that raise new questions)")
    p.set_defaults(fn=cmd_daemon)

    p = sub.add_parser(
        "daily",
        help="one day: read papers, formalize their problems, prove, explain, publish",
        description="The daily research cycle. The scout reads the day's papers and "
        "lists their open problems; the Proposer states the best of them in Lean; "
        "the Manager triages; the Prover proves what it can (the rest stays open); "
        "the Interpreter explains what was proved; then a News entry, a commit of "
        "this run's files, and scripts/publish.py --push.",
    )
    p.add_argument("--hours", type=float, help="wall-clock cap (default daily_hours)")
    p.add_argument("--cost", type=float, help="USD cap (default daily_cost_usd)")
    p.add_argument("--problems", type=int, help="list entries to formalize")
    p.add_argument("--max-papers", type=int, help="papers to read in full")
    p.add_argument("--no-scout", action="store_true", help="skip the reading")
    p.add_argument("--no-commit", action="store_true", help="do not commit or push this repo")
    p.add_argument("--no-publish", action="store_true", help="no News, commit or site update")
    p.add_argument(
        "--no-explain", action="store_true",
        help="publish without waiting for explanations (run --phase explain after)",
    )
    p.add_argument(
        "--phase",
        choices=["all", "machine", "read", "prove", "report", "publish", "explain",
                 "weekly"],
        default="all",
        help="read: the papers into the open-problem list. prove: triage, the Prover "
        "over the whole queue, explanations. publish: News, commit and site. explain: "
        "missing explanations, then the site again. weekly: on a Sunday (the last day "
        "of a month), the week's (month's) report, commit and site. report: "
        "logs/daily-<day>.md, what is waiting. machine: the agents do everything "
        "(read, formalize, pose, prove, explain). all: machine, publish, weekly.",
    )
    p.set_defaults(fn=cmd_daily)

    p = sub.add_parser(
        "add",
        help="insert statements (and proofs) written outside the agents, through Lean",
        description=cmd_add.__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    p.add_argument("spec", help="JSON file with a list of declarations")
    p.add_argument("--daily", action="store_true", help="count them on today's daily run")
    p.add_argument("--roundtrip", dest="roundtrip", action="store_const", const="all",
                   default="claims",
                   help="round-trip every new item (default: literature, original, erratum)")
    p.add_argument("--no-roundtrip", dest="roundtrip", action="store_const", const="off",
                   help="round-trip none")
    p.add_argument("--origin", default=OPERATOR, help="recorded as the node's origin")
    p.add_argument("--batch", type=int, default=1, metavar="N",
                   help="build up to N new modules in one `lake build` (each still checked on its own)")
    p.add_argument("--override-memory", default="", metavar="REASON",
                   help="add statements memory refuses, recording why")
    p.set_defaults(fn=cmd_add)

    p = sub.add_parser(
        "import",
        help="Lean proofs written by someone else: cite them exactly, compile them here",
        description=cmd_import.__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    p.add_argument("spec", help="JSON file with a list of imports")
    p.add_argument("--estimate", action="store_true",
                   help="fetch, compare, check license and budget; no Lean")
    p.add_argument("--show-diff", action="store_true", help="print the diff of adapted declarations")
    p.add_argument("--license-note", default="", metavar="WHY",
                   help="import under a license that is not permissive (or none), recording why")
    p.add_argument("--daily", action="store_true", help="count them on today's daily run")
    p.add_argument("--roundtrip", action="store_true", help="also run the round-trip check")
    p.add_argument("--origin", default="operator:import", help="recorded as the node's origin")
    p.add_argument("--batch", type=int, default=1, metavar="N",
                   help="build up to N modules in one `lake build` (each still checked on its own)")
    p.add_argument("--override-memory", default="", metavar="REASON",
                   help="add statements memory refuses, recording why")
    p.set_defaults(fn=cmd_import)

    p = sub.add_parser(
        "compute",
        help="run a Python script in the sandbox and record it as an experiment",
        description=cmd_compute.__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    p.add_argument("script")
    p.add_argument("--question", required=True, help="what the computation is meant to find out")
    p.add_argument("--about", default="", help="the statement or node it concerns")
    p.add_argument("--topic", default="")
    p.add_argument("--channel", default="computation",
                   choices=["computation", "counterexample", "toy_example"])
    p.add_argument("--agent", default=OPERATOR)
    p.add_argument("--sage", action="store_true",
                   help="run it under SageMath (`compute_sage_python`); start with `from sage.all import *`")
    p.add_argument("--timeout", type=float, default=0,
                   help="seconds (default: compute_timeout, or compute_sage_timeout with --sage)")
    p.add_argument("--mem-mb", type=int, default=0)
    p.add_argument("--threads", type=int, default=0)
    p.add_argument("--thread", default="", metavar="RT-n",
                   help="the research thread the computation is for")
    p.add_argument("--use", default="", metavar="TOOL[,TOOL]",
                   help="put these tools' functions (state/tools, `aftd tools list`) in front of the script")
    p.add_argument("--long", type=float, default=0, metavar="HOURS",
                   help="queue it as a long job of up to HOURS, run in the background "
                        "(long_compute_*); the session goes on")
    p.set_defaults(fn=cmd_compute)

    p = sub.add_parser("jobs", help="long computations: list, show, run (the scheduler), exec")
    p.add_argument("action", nargs="?", default="list", choices=["list", "show", "run", "exec"])
    p.add_argument("ref", nargs="?", default="", help="J-n (show, exec)")
    p.add_argument("--about", default="", help="list: the statement they concern")
    p.set_defaults(fn=cmd_jobs)

    p = sub.add_parser(
        "thread",
        help="research threads: hard questions worked on across days",
        description=cmd_thread.__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    p.add_argument("action", choices=["today", "list", "show", "candidates", "open", "log",
                                      "pause", "resume", "close"])
    p.add_argument("ident", nargs="?", default="", help="RT-n, or a node name (open)")
    p.add_argument("--why", default="", help="open, pause, resume, close: the reason")
    p.add_argument("--title", default="", help="open: a one-line title")
    p.add_argument("--tried", default="", help="log: what this session tried")
    p.add_argument("--found", default="", help="log: what it found out")
    p.add_argument("--next", default="", help="log: what the next session should do")
    p.add_argument("--agent", default=OPERATOR)
    p.add_argument("--all", action="store_true", help="list: closed threads too")
    p.add_argument("--limit", type=int, default=8)
    p.set_defaults(fn=cmd_thread)

    p = sub.add_parser(
        "retire",
        help="retire a statement with a verdict memory keeps",
        description=cmd_retire.__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    p.add_argument("name")
    p.add_argument("--verdict", required=True, choices=list(RETIRE_VERDICTS))
    p.add_argument("--reason", required=True, help="the evidence: what shows it")
    p.add_argument("--agent", default=OPERATOR if _AGENT else "cli")
    p.set_defaults(fn=cmd_retire)

    p = sub.add_parser(
        "memory",
        help="the long-term memory: what was tried, failed, computed",
        description=cmd_memory.__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    p.add_argument("action", choices=["search", "show", "open", "unblock", "backfill", "stats"])
    p.add_argument("query", nargs="?", default="", help="search text, or a node name / fingerprint")
    p.add_argument("--topic")
    p.add_argument("--verdict")
    p.add_argument("--limit", type=int, default=20)
    p.add_argument("--reason", default="", help="unblock: why it may be tried again")
    p.add_argument("--trail", action="store_true",
                   help="show: each attempt's last candidate and raw tool calls")
    p.set_defaults(fn=cmd_memory)

    p = sub.add_parser(
        "provenance",
        help="where each result comes from: list what does not say, or relabel",
        description=cmd_provenance.__doc__,
    )
    p.add_argument("action", choices=["missing", "set"])
    p.add_argument("spec", nargs="?", default="", help="set: JSON list of {name, provenance, source}")
    p.add_argument("--meta-only", action="store_true",
                   help="set: leave the Lean modules alone (a header change makes "
                   "`lake build` recompile everything that imports them)")
    p.set_defaults(fn=cmd_provenance)

    p = sub.add_parser("screen", help="screen the open problems: a cheap computed look at "
                       "each, sprints for those with a signal")
    p.add_argument("action", nargs="?", default="list", choices=["list", "run", "promote"])
    p.add_argument("ids", nargs="*", help="run: these problems (OP-n), screened or not")
    p.add_argument("--limit", type=int, default=5, help="run: how many of the pool")
    p.add_argument("--shard", default="", help="run: i/k, the problems with id %% k == i")
    p.add_argument("--all", action="store_true", help="list: those with no signal too")
    p.set_defaults(fn=cmd_screen)

    p = sub.add_parser("improve", help="the improver: the prover's policy, benched and promoted")
    p.add_argument("action", nargs="?", default="status",
                   choices=["status", "hash", "current", "tag", "complete", "register", "check",
                            "verdict", "promote", "log"])
    p.add_argument("args", nargs="*", help="tag SPLIT | complete TAG | register SPLIT TAG | "
                   "check FILE | verdict dev|test BASE CAND | promote FILE WHY | log TEXT")
    p.set_defaults(fn=cmd_improve)

    p = sub.add_parser("followup", help="research compounding: a result's technique note "
                       "and the follow-up questions it opens")
    p.add_argument("action", nargs="?", default="list", choices=["list", "next", "index"],
                   help="next: the result whose follow-up is due (exit 1: none); "
                        "index: rewrite state/techniques/INDEX.md")
    p.add_argument("--mark", action="store_true", help="next: record that its session starts")
    p.set_defaults(fn=cmd_followup)

    p = sub.add_parser("tools", help="the agents' own tool library: reusable compute "
                       "functions, kept by use")
    p.add_argument("action", nargs="?", default="list", choices=["list", "show", "add"])
    p.add_argument("name", nargs="?", help="show: the tool")
    p.add_argument("--file", help="add: the Python module (docstring first, a _selftest())")
    p.add_argument("--as", dest="name_as", help="add: its name (default: the file's stem)")
    p.add_argument("--by", default="", help="add: who wrote it")
    p.set_defaults(fn=cmd_tools)

    p = sub.add_parser("campaign", help="the campaigns for a top-tier result: sessions, "
                       "blueprints, their lemmas")
    p.add_argument("action", nargs="?", default="show", choices=["show", "postmortem", "adopt"],
                   help="postmortem: write one for each campaign given up that has none; "
                        "adopt: start the next picks in the free slots (campaign_autostart)")
    p.set_defaults(fn=cmd_campaign)

    p = sub.add_parser("literature-audit", help="what Lean made of the papers read: "
                       "results stated, proved, refuted (errata)")
    p.add_argument("--write", action="store_true", help="write state/literature-audit.md")
    p.set_defaults(fn=cmd_literature_audit)

    p = sub.add_parser("reuse", help="try the theorems proved lately on similar statements "
                       "still to prove")
    p.add_argument("--hours", type=float, default=3.0)
    p.add_argument("--max-tries", type=int, default=60)
    p.set_defaults(fn=cmd_reuse)

    p = sub.add_parser("inbox", help="Claude Code's inbox: what the agents handed up")
    p.add_argument("action", nargs="?", default="list",
                   choices=["list", "next", "show", "done", "return", "thread", "release",
                            "reopen", "assign", "due", "deepen", "stats"])
    p.add_argument("ident", nargs="?", default="",
                   help="IN-n (show, done, return, thread, release, reopen, assign)")
    p.add_argument("--note", default="",
                   help="done: what was done; return: why; thread: the RT-n it goes on in; "
                        "release, reopen: what the next session should know")
    p.add_argument("--urgent", action="store_true", help="next: only an urgent item")
    p.add_argument("--busy", type=int, default=0, help="due: sessions already running")
    p.add_argument("--days", type=float, default=7, help="stats: how far back")
    p.add_argument("--agent", default=os.environ.get("AFTD_AGENT", "claude"),
                   choices=["claude", "codex"], help="due, next: whose hours apply; assign: to whom")
    p.add_argument("--by", default=os.environ.get("AFTD_FRONTIER", "Claude Code"),
                   help="next: who takes it")
    p.add_argument("-v", "--verbose", action="store_true")
    p.set_defaults(fn=cmd_inbox)

    p = sub.add_parser("candidates", help="the agents' questions waiting for review")
    p.add_argument("action", nargs="?", default="list",
                   choices=["list", "adopt", "drop", "pitch", "outcomes", "sources"])
    p.add_argument("ref", nargs="?", default="",
                   help="QC-n (adopt, drop); pitch: a JSON file of questions (scripts/codex_propose.md)")
    p.add_argument("--by", default=os.environ.get("AFTD_AGENT", "codex"),
                   help="pitch: who raised the questions")
    p.add_argument("--why", default="", help="drop: the reason, kept in memory of the review")
    p.add_argument("--interest", type=int, default=3, help="adopt: 1..5")
    p.add_argument("--tractability", type=int, default=3, help="adopt: 1..5")
    p.add_argument("--all", action="store_true", help="list: decided ones too")
    p.add_argument("--write", action="store_true",
                   help="outcomes: write state/question_outcomes.md instead of printing")
    p.add_argument("-v", "--verbose", action="store_true")
    p.set_defaults(fn=cmd_candidates)

    p = sub.add_parser("blog", help="the research blog's drafts: draft, list, show, approve, drop")
    p.add_argument("action", nargs="?", default="list",
                   choices=["draft", "list", "show", "approve", "drop", "tier", "publish",
                            "tweet", "tweets", "tweeted"])
    p.add_argument("slug", nargs="?", default="", help="the post (show, approve, drop)")
    p.add_argument("--days", type=int, default=None, help="draft: how far back (blog_days)")
    p.add_argument("--by", default=os.environ.get("AFTD_FRONTIER", "Claude Code"),
                   help="approve: the reviewer, as printed")
    p.add_argument("--why", default="", help="drop: the reason; tweeted: why it will not be posted")
    p.add_argument("--tweet", default="", help="approve, tier (needed for top), tweet: the "
                   "result's tweet, without the link")
    p.add_argument("--tier", default="", choices=["", "low", "medium", "top"],
                   help="approve (replaces the drafter's), tier: the result's weight")
    p.add_argument("--tier-why", default="", help="approve, tier: why this tier, in one sentence")
    p.add_argument("--all", action="store_true", help="list: approved and dropped ones too")
    p.add_argument("-v", "--verbose", action="store_true",
                   help="list: each one's abstract and why it is research-level")
    p.set_defaults(fn=cmd_blog)

    p = sub.add_parser("check", help="consistency checks: what ran and left nothing behind")
    p.add_argument("--write", action="store_true", help="also write logs/checks-<day>.md")
    p.set_defaults(fn=cmd_check)

    p = sub.add_parser("bundles", help="the REPL's preload bundles: build or status")
    p.add_argument("action", choices=["build", "status"])
    p.add_argument("--max", type=int, default=None, help="build: at most this many new bundles")
    p.set_defaults(fn=cmd_bundles)

    p = sub.add_parser("bench", help="the prover benchmark: freeze items, run a policy, report")
    p.add_argument("action", choices=["freeze", "run", "report"])
    p.add_argument("tags", nargs="*", help="report: the runs to compare (first two are paired)")
    p.add_argument("--suite", default="prover-v1", help="tests/bench/<suite>.json")
    p.add_argument("--db", help="freeze: the database to pick from (default: this config's)")
    p.add_argument("--easy", type=int, default=40)
    p.add_argument("--hard", type=int, default=60)
    p.add_argument("--op", type=int, default=50)
    p.add_argument("--seed", type=int, default=0)
    p.add_argument("--split", default="dev", choices=["dev", "test", "all"])
    p.add_argument("--stratum", choices=["easy", "hard", "op"])
    p.add_argument("--tag", help="run: the run's name under state/bench/ (resumes if it exists)")
    p.add_argument("--provider", help="run: gemini | deepseek | anthropic")
    p.add_argument("--model", help="run: the prover model")
    p.add_argument("--max-turns", type=int, help="run: the prover's turn budget")
    p.add_argument("--system", help="run: a file replacing the prover's base prompt (the policy)")
    p.add_argument("--workers", type=int, default=6)
    p.add_argument("--limit", type=int)
    p.add_argument("--keep-db", action="store_true", help="run: keep the database copy")
    p.set_defaults(fn=cmd_bench)

    p = sub.add_parser("research", help="the day's research-level results, and the candidates")
    p.add_argument("--day", default="", help="YYYY-MM-DD (default: AFTD_DAY, else today)")
    p.set_defaults(fn=cmd_research)

    p = sub.add_parser("problems", help="the open-problem list")
    p.add_argument(
        "action",
        nargs="?",
        default="list",
        choices=["list", "show", "export", "papers", "add", "set-status", "link", "stating"],
        help="list | show OP-n | export | papers (what the scout read) | add | "
        "set-status OP-n STATUS | link OP-n NODE | stating start|done (Claude Code's "
        "stating pass; the formalize lane waits for it)",
    )
    p.add_argument("ident", nargs="?", default="", help="OP-n")
    p.add_argument("value", nargs="?", default="", help="status (set-status) or node (link)")
    p.add_argument("--status", help="filter (list): open,formalized,reported_solved,settled_in_lean,dropped")
    p.add_argument("--topic")
    p.add_argument("--out", help="export path (default: open_problems_md)")
    p.add_argument("--limit", type=int, default=50)
    p.add_argument("--role", choices=list(LINK_ROLES), default="statement")
    p.add_argument("--note", help="set-status: why")
    p.add_argument("--title", default="")
    p.add_argument("--statement", default="", help="add: text, or @file")
    p.add_argument("--origin", choices=["stated", "proposed"], default="stated")
    p.add_argument("--source", default="")
    p.add_argument("--location", default="")
    p.add_argument("--quote", default="")
    p.add_argument("--rationale", default="")
    p.add_argument("--formalization", default="")
    p.add_argument("--tractability", type=int, default=3)
    p.add_argument("--interest", type=int, default=3)
    p.add_argument("-v", "--verbose", action="store_true")
    p.set_defaults(fn=cmd_problems)

    p = sub.add_parser("verify", help="re-verify everything offline with `lake build`")
    p.set_defaults(fn=cmd_verify)
    return ap


def main(argv: list[str] | None = None) -> int:
    try:  # so `aftd status | head` exits quietly instead of raising BrokenPipe
        signal.signal(signal.SIGPIPE, signal.SIG_DFL)
    except (AttributeError, ValueError):
        pass
    args = build_parser().parse_args(argv)
    cfg = Config.load(args.config)
    return args.fn(args, cfg)


if __name__ == "__main__":
    sys.exit(main())
