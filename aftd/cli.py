"""Command line interface."""

from __future__ import annotations

import argparse
import json
import shutil
import signal
import subprocess
import sys
import time
from pathlib import Path

from .agents.interpreter import Interpretation, Interpreter, interpretable
from .agents.roundtrip import RoundTrip
from .agents.scout import Scout, entry_from_arxiv
from .config import Config
from .kb import KnowledgeBase, OpenProblems, Store, provenance
from .kb.open_problems import LINK_ROLES, STORED_STATUSES
from .kb.questions import check_axis
from .kb.curriculum import DOMAIN_BY_NAME, DOMAIN_NAMES, all_topics
from .kb.curriculum import install as install_curriculum
from .lean import DEFINITION_KINDS, LeanEnv, module_of
from .llm import estimate_cost, make_llm
from .orchestrator import Orchestrator
from .search import Corpus, Retrieval, fetch_arxiv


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
    return 0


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
    open_problem_role (statement | negation | partial), prover (agents |
    claude: who should prove it -- the agents' Prover skips statements
    assigned to claude), approach (what the proof does, or why it failed --
    kept in memory either way), and -- required for an `original` theorem not
    tied to an open problem -- axis, baseline, delta (what known result it varies,
    along which axis, and what changed; see aftd/kb/questions.py). An item whose
    name is already in the knowledge
    base is only given its proof and/or its prover. A theorem without a proof
    goes in unproved, marked as such.

    Memory applies here as everywhere: a statement already refused (under any
    name) is refused again, with the reason and what would allow a retry.
    `--override-memory REASON` goes past it, and the reason is recorded.
    """
    import datetime as dt

    from .daily import DirLock

    items = json.loads(_read_arg(args.spec if args.spec.startswith("@") else "@" + args.spec))
    store = Store(cfg.db_path)
    ops = OpenProblems(store)
    slot = DirLock(cfg.kb_slot_prefix, "Lean slot", cfg.daily_slot_wait_hours * 3600, _p)
    if not slot.acquire(slots=cfg.kb_slots):
        _p("no free Lean slot")
        return 1
    failures = 0
    try:
        kb = KnowledgeBase.open(cfg, store, log=lambda m: _p("   " + m))
        kb.env.ensure_ready()
        rt = RoundTrip(cfg, make_llm(cfg, log=_p), store, log=_p, env=kb.env) if args.roundtrip else None
        day = dt.date.today().isoformat()
        for it in items:
            name = it.get("name", "").strip()
            node = store.by_name(name)
            if node is None:
                problem = ops.get(it["open_problem"]) if it.get("open_problem") else None
                if it.get("open_problem") and problem is None:
                    _p(f"FAILED {name}: no list entry {it['open_problem']}")
                    failures += 1
                    continue
                role = it.get("open_problem_role") or "statement"
                meta = {k: it[k].strip() for k in ("provenance", "source", "rationale", "plan")
                        if isinstance(it.get(k), str) and it[k].strip()}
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
                if it.get("prover") in ("agents", "claude"):
                    meta["assigned_prover"] = it["prover"]
                if problem is not None:
                    meta.update(open_problem_id=problem.id, open_problem_role=role)
                    if role in ("statement", "negation"):
                        meta.update(open_problem=True, max_decompositions=6)
                if rt is not None:
                    lean = (it["statement"].strip() if it.get("kind", "theorem") == "theorem"
                            else f"{it['statement'].strip()} {it.get('body', '').strip()}")
                    res = rt.check(name=name, kind=it.get("kind", "theorem"), lean=lean,
                                   informal=it.get("informal", ""))
                    meta["roundtrip"] = res.to_meta()
                    if not res.ok and res.verdict != "error":
                        _p(f"FAILED {name}: round trip\n{res.report()}")
                        failures += 1
                        continue
                res = kb.add_declaration(
                    name=name, kind=it.get("kind", "theorem"), topic=it.get("topic", ""),
                    statement=it.get("statement", ""), body=it.get("body", ""),
                    informal=it.get("informal", ""), doc=it.get("doc", ""),
                    depends_on=it.get("depends_on") or [], interest=float(it.get("interest", 3)),
                    origin=args.origin, meta=meta, override_memory=args.override_memory or "",
                )
                if not res.ok or res.node is None:
                    _p(f"FAILED {name}: {res.reason}")
                    failures += 1
                    continue
                node = res.node
                if problem is not None:
                    ops.link(problem.id, name, role)
                _p(f"added {name} [{node.status}]")
            else:
                meta = dict(node.meta)
                if args.daily and not meta.get("daily") and it.get("proof"):
                    # Proved on the day's account: the day's report and commit include it.
                    meta["daily"] = day
                if it.get("prover") in ("agents", "claude"):
                    meta["assigned_prover"] = it["prover"]
                if meta != node.meta:
                    store.update(node.id, meta=meta)
                    node = store.get(node.id)
                    if "proof" not in it:
                        _p(f"updated {name}")
            if it.get("proof") and node.status != "proved":
                ok = kb.accept_proof(node, it["proof"], it.get("helpers", ""))
                why = "" if ok else (kb.last_rejection or kb.verify_proof(
                    node, it["proof"], it.get("helpers", "")).report())
                kb.memory.record_attempt(
                    kind="prove", outcome="proved" if ok else "failed", node=node,
                    agent=args.origin, channel="" if ok else "failed_path",
                    approach=it.get("approach", ""), error_excerpt=why[-2000:],
                    meta={"candidate": (it.get("helpers", "") + "\n\n" + it["proof"]).strip()[:8000],
                          "topic": node.topic},
                )
                if ok:
                    _p(f"proved {name}")
                else:
                    failures += 1
                    _p(f"FAILED to prove {name}:\n{why[:3000]}")
        kb.env.shutdown()
    finally:
        slot.release()
    _p(f"{len(items) - failures} of {len(items)} done")
    return 1 if failures else 0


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
        _p(f"  source   {p.source} {p.location}  {p.source_title}")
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
        lean = n.statement if n.kind == "theorem" else n.source()
        res = rt.check(name=n.name, kind=n.kind, lean=lean, informal=n.informal)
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
        nodes = [n for n in (store.by_name(args.name),) if n]
        if not nodes:
            _p(f"no node named {args.name}")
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
        if args.verbose or args.name:
            _p("")
            _p(doc)
        if fresh and args.write:
            meta = dict(n.meta)
            meta["interpretation"] = it.to_meta()
            store.update(n.id, meta=meta)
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

    p = sub.add_parser("status", help="counts and per-topic coverage")
    p.add_argument("--domain", help="comma-separated domains, or 'all'")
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
    p.add_argument("--name", help="one node, by name")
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
        choices=["all", "machine", "read", "prove", "report", "publish", "explain"],
        default="all",
        help="read: the papers into the open-problem list. prove: triage, the Prover "
        "over the whole queue, explanations. publish: News, commit and site. explain: "
        "missing explanations, then the site again. report: "
        "logs/daily-<day>.md, what is waiting. machine: the agents do everything "
        "(read, formalize, pose, prove, explain). all: machine, then publish.",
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
    p.add_argument("--roundtrip", action="store_true", help="also run the round-trip check")
    p.add_argument("--origin", default="operator:claude", help="recorded as the node's origin")
    p.add_argument("--override-memory", default="", metavar="REASON",
                   help="add statements memory refuses, recording why")
    p.set_defaults(fn=cmd_add)

    p = sub.add_parser(
        "memory",
        help="the long-term memory: what was tried, failed, computed",
        description=cmd_memory.__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    p.add_argument("action", choices=["search", "show", "unblock", "backfill", "stats"])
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

    p = sub.add_parser("problems", help="the open-problem list")
    p.add_argument(
        "action",
        nargs="?",
        default="list",
        choices=["list", "show", "export", "papers", "add", "set-status", "link"],
        help="list | show OP-n | export | papers (what the scout read) | add | "
        "set-status OP-n STATUS | link OP-n NODE",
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
