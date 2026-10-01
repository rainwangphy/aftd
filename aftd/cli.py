"""Command line interface."""

from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path

from .config import Config
from .curriculum import DOMAIN_BY_NAME, DOMAIN_NAMES
from .curriculum import install as install_curriculum
from .agents.interpreter import Interpretation, Interpreter, interpretable
from .kb import KnowledgeBase
from .lean import DEFINITION_KINDS, LeanEnv
from .literature import Corpus, fetch_arxiv
from .llm import make_llm
from .orchestrator import Orchestrator
from .retrieval import Retrieval
from .roundtrip import RoundTrip
from .store import Store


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
    kb = KnowledgeBase(
        cfg,
        store,
        LeanEnv(cfg, committed_log=lambda: [], domain_of=store.domain_of_node),
    )
    proved = store.proved_in_order()
    if not proved:
        _p("nothing to verify")
        return 0
    for n in proved:
        kb._materialise(n)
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
        from .curriculum import all_topics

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
        import shutil
        import subprocess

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
        kb_holder: dict = {}
        env = LeanEnv(
            cfg,
            committed_log=lambda: kb_holder["kb"].committed_log(),
            domain_of=store.domain_of_node,
        )
        kb_holder["kb"] = KnowledgeBase(cfg, store, env)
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
        holder: dict = {}
        env = LeanEnv(
            cfg,
            committed_log=lambda: holder["kb"].committed_log(),
            domain_of=store.domain_of_node,
        )
        holder["kb"] = KnowledgeBase(cfg, store, env)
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


# ------------------------------------------------------------------- rename
def cmd_rename(args, cfg: Config) -> int:
    """Correct a node's name, re-verifying it in Lean under the new one."""
    store = Store(cfg.db_path)
    holder: dict = {}
    env = LeanEnv(
        cfg,
        committed_log=lambda: holder["kb"].committed_log(),
        log=_p,
        domain_of=store.domain_of_node,
    )
    kb = KnowledgeBase(cfg, store, env, log=_p)
    holder["kb"] = kb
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
        prog="aftd", description="Autonomous formalization of TCS in Lean 4"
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
    p.add_argument("--out", help="also write every explanation to this Markdown file")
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

    p = sub.add_parser("verify", help="re-verify everything offline with `lake build`")
    p.set_defaults(fn=cmd_verify)
    return ap


def main(argv: list[str] | None = None) -> int:
    try:  # so `aftd status | head` exits quietly instead of raising BrokenPipe
        import signal as _signal

        _signal.signal(_signal.SIGPIPE, _signal.SIG_DFL)
    except (AttributeError, ValueError):
        pass
    args = build_parser().parse_args(argv)
    cfg = Config.load(args.config)
    return args.fn(args, cfg)


if __name__ == "__main__":
    sys.exit(main())
