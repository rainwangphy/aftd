"""A frozen benchmark for the prover: replay statements the knowledge base
has already settled, under a fixed budget, and count what a policy proves.

It is the measuring stick for changing the agents themselves (a prompt, a
model, a turn budget): a change is kept when it proves more of the same items,
not when the daily counts look better -- those move with what gets proposed.

  freeze   pick items from the live database into tests/bench/<suite>.json
  run      replay a split on a copy of the database, results in state/bench/<tag>/
  report   solved per stratum, and run against run on the items both tried

An item is a proved theorem replayed as it stood when it was first tried:

- **time travel.** Only nodes proved before its first prove attempt are in
  view (`cutoff_ts`): the target itself, and the lemmas whoever solved it
  added afterwards, are hidden from search, and a proof that uses one is
  rejected after Lean accepts it (Lean says which constants it uses).
- **cold.** No memory tools and no history of the item: memory would hand
  over the winning approach.
- **sealed.** The run works on a copy of the database, so its events,
  experiments and usage never reach the live one, and nothing is accepted
  into the knowledge base -- a verified proof is counted, not stored.

Strata: `easy` -- the prover proved it on its first try; `hard` -- the prover
tried and failed, and Codex or Claude Code proved it later; `op` -- Codex or
Claude Code proved it without the prover ever trying.

Helpers: after a proof the stored helpers mix the statement's own definitions
with the solver's lemmas, and the original split is not kept. Both are already
in the REPL (the target's module is preloaded), so the replay re-declares
nothing: it keeps the helpers' `open`/`universe`/`set_option` commands, and
the check is per constant -- what the statement itself uses is allowed, any
other constant of the target's module (the solver's lemmas) is not.
"""

from __future__ import annotations

import hashlib
import json
import random
import re
import sqlite3
import threading
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import replace
from pathlib import Path
from typing import Any

from .agents.prover import Prover
from .agents.base import ToolOutcome
from .kb import KnowledgeBase, Node, Store
from .kb.knowledge_base import _IDENT, OPEN_PROBLEM_NOTE, proof_source, shared_aux
from .lean.source import declared_names
from .search import Retrieval

HARD_AGENTS = ("operator:codex", "operator:claude", "codex")
FAILED = ("failed", "budget", "decomposed", "problem")
NO_MEMORY_TOOLS = {"memory_search", "memory_ask", "request_escalation"}

BENCH_NOTE = """\
### Benchmark rule
Only knowledge-base declarations that existed when this statement was first
tried are in scope: search shows only those, and a proof that uses a later one
is rejected after Lean accepts it.
"""


def suite_path(cfg, suite: str) -> Path:
    p = Path(suite)
    return p if p.suffix == ".json" and p.exists() else Path(cfg.root) / "tests" / "bench" / f"{suite}.json"


def run_dir(cfg, tag: str) -> Path:
    return Path(cfg.root) / "state" / "bench" / tag


def rename_target(statement: str, name: str, new: str) -> str | None:
    """The statement with its declaration renamed, or None when its header
    does not name `name` once. The proved original stays in the REPL, so the
    replayed one needs a fresh name."""
    pat = re.compile(r"(\b(?:theorem|lemma)\s+)" + re.escape(name) + r"(?![A-Za-z0-9_.'!?₀-₉])")
    if len(pat.findall(statement)) != 1:
        return None
    return pat.sub(lambda m: m.group(1) + new, statement, count=1)


_COMMAND = re.compile(r"^(open\s|universe\s|set_option\s)")


def helper_commands(helpers: str) -> str:
    """The helpers' top-level commands a statement may need to parse: `open`,
    `universe`, and a `set_option` that is not `... in` a declaration."""
    keep = [l for l in helpers.splitlines()
            if _COMMAND.match(l) and not l.rstrip().endswith(" in")]
    return "\n".join(keep)


def helper_blocks(helpers: str, names: set[str]) -> str:
    """The blank-line-separated blocks of `helpers` that declare one of `names`."""
    out = []
    for block in re.split(r"\n\s*\n", helpers):
        if set(declared_names(block)) & names:
            out.append(block.strip())
    return "\n\n".join(out)


def hidden_helpers(orig: Node | None, stmt_consts: set[str]) -> set[str]:
    """The target's helper declarations its statement does not use."""
    names = set(declared_names((orig.meta.get("helpers") or "") if orig else ""))
    short = {c.rsplit(".", 1)[-1] for c in stmt_consts}
    return {n for n in names if n not in stmt_consts and n.rsplit(".", 1)[-1] not in short}


def _split(node_id: str) -> str:
    return "dev" if int(hashlib.sha1(node_id.encode()).hexdigest(), 16) % 2 == 0 else "test"


# ------------------------------------------------------------------ freeze
def freeze(db_path: Path, out: Path, *, easy: int = 40, hard: int = 60, op: int = 50,
           seed: int = 0) -> dict:
    """Pick the items. Reads the database only."""
    c = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True)
    c.row_factory = sqlite3.Row
    rows = c.execute(f"""
        WITH first AS (SELECT node_id, MIN(ts) ts0, MIN(id) id0 FROM attempts
                       WHERE kind='prove' AND node_id IS NOT NULL GROUP BY node_id),
             win AS (SELECT node_id, MIN(id) pid FROM attempts
                     WHERE kind='prove' AND outcome='proved' GROUP BY node_id)
        SELECT n.id, n.name, n.kind, n.topic, n.informal, n.statement, n.meta,
               f.ts0, a.agent, a.model, a.turns,
               (SELECT COUNT(*) FROM attempts b WHERE b.node_id=n.id AND b.kind='prove'
                  AND b.id < w.pid AND b.agent='prover'
                  AND b.outcome IN ({','.join('?' * len(FAILED))})) AS prover_fails,
               (SELECT COUNT(*) FROM attempts b WHERE b.node_id=n.id AND b.kind='prove'
                  AND b.id < w.pid) AS before
        FROM nodes n JOIN first f ON f.node_id=n.id JOIN win w ON w.node_id=n.id
        JOIN attempts a ON a.id=w.pid
        WHERE n.status='proved' AND n.kind IN ('theorem','lemma')""", FAILED).fetchall()
    pools: dict[str, list[dict]] = {"easy": [], "hard": [], "op": []}
    skipped = {"rename": 0, "other": 0}
    for r in rows:
        meta = json.loads(r["meta"] or "{}")
        if r["agent"] == "prover" and r["before"] == 0:
            stratum = "easy"
        elif r["agent"] in HARD_AGENTS and r["prover_fails"] > 0:
            stratum = "hard"
        elif r["agent"] in HARD_AGENTS and r["before"] == 0:
            stratum = "op"
        else:
            skipped["other"] += 1
            continue
        bench_name = r["name"] + "_bench"
        stmt = rename_target(r["statement"], r["name"], bench_name)
        if stmt is None:
            skipped["rename"] += 1
            continue
        pools[stratum].append({
            "id": r["id"], "name": r["name"], "bench_name": bench_name,
            "topic": r["topic"], "stratum": stratum, "split": _split(r["id"]),
            "cutoff_ts": r["ts0"], "informal": r["informal"], "statement": stmt,
            "commands": helper_commands(meta.get("helpers") or ""),
            "original": {"agent": r["agent"], "model": r["model"], "turns": r["turns"],
                         "prover_fails": r["prover_fails"]},
        })
    rng = random.Random(seed)
    items: list[dict] = []
    for stratum, k in (("easy", easy), ("hard", hard), ("op", op)):
        pool = sorted(pools[stratum], key=lambda x: x["id"])
        items += rng.sample(pool, min(k, len(pool)))
    suite = {
        "name": out.stem, "created": time.strftime("%Y-%m-%d %H:%M"), "seed": seed,
        "pool": {k: len(v) for k, v in pools.items()}, "skipped": skipped,
        "items": sorted(items, key=lambda x: (x["stratum"], x["split"], x["name"])),
    }
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(suite, indent=1, ensure_ascii=False) + "\n")
    return suite


# ------------------------------------------------------------- the view
class TimeView:
    """The store as it stood at `cutoff`: proved nodes proved before it, and
    whatever the target's own statement uses. Everything else passes through."""

    def __init__(self, store: Store, proved_at: dict[str, float], cutoff: float,
                 allowed: set[str]):
        self._s = store
        self._at = proved_at
        self.cutoff = cutoff
        self.allowed = allowed

    def __getattr__(self, k):
        return getattr(self._s, k)

    def visible(self, n: Node | None) -> bool:
        if n is None:
            return False
        if n.id in self.allowed:
            return True
        return n.status == "proved" and self._at.get(n.id, 0.0) < self.cutoff

    def _keep(self, nodes, limit: int | None = None) -> list[Node]:
        out = [n for n in nodes if self.visible(n)]
        return out[:limit] if limit else out

    def search(self, query: str, limit: int = 25, include_failed: bool = False) -> list[Node]:
        return self._keep(self._s.search(query, limit=limit * 6), limit)

    def by_name(self, name: str) -> Node | None:
        n = self._s.by_name(name)
        return n if self.visible(n) else None

    def get(self, node_id: str) -> Node | None:
        n = self._s.get(node_id)
        return n if self.visible(n) else None

    def direct_deps(self, node_id: str) -> list[Node]:
        return self._keep(self._s.direct_deps(node_id))

    def dependents(self, node_id: str) -> list[Node]:
        return self._keep(self._s.dependents(node_id))

    def nodes(self, *a, limit: int | None = None, **kw) -> list[Node]:
        got = self._s.nodes(*a, limit=(limit * 6 if limit else None), **kw)
        return self._keep(got, limit)


def proof_times(store: Store) -> dict[str, float]:
    """When each node was first proved: its first `node_proved` event, or for
    one imported proved, when it was added."""
    at: dict[str, float] = {}
    for nid, ts in store.conn.execute(
            "SELECT node_id, MIN(ts) FROM events WHERE node_id IS NOT NULL AND "
            "((agent='kb' AND kind='node_proved') OR (agent='operator:import' AND "
            "kind='node_added')) GROUP BY node_id"):
        at[nid] = ts
    return at


# ------------------------------------------------------------- the prover
class BenchProver(Prover):
    """The production prover with memory off, the view rolled back, and
    `submit_proof` that counts a proof instead of storing it."""

    name = "prover"

    def __init__(self, *a, view: TimeView, target_id: str, target_name: str,
                 stmt_consts: set[str], hidden_helpers: set[str] = frozenset(),
                 system: str = "", **kw):
        super().__init__(*a, **kw)
        self.view = view
        self.target_id = target_id
        self.target_name = target_name
        self.stmt_consts = stmt_consts
        # The target's helper declarations its statement does not use: the
        # solver's lemmas. Lean's answer covers them; the text fallback needs names.
        self.hidden_helpers = set(hidden_helpers)
        self.system_override = system
        self.leaks: list[str] = []
        self.proof: dict[str, str] = {}

    def base_prompt(self) -> str:
        """The policy under test (`--system`): it replaces the prover's base
        text; the computing part follows as in production."""
        return self.system_override or super().base_prompt()

    def tools(self):
        return [t for t in super().tools() if t.name not in NO_MEMORY_TOOLS]

    def used_later(self, source: str) -> list[str]:
        """Knowledge-base declarations `source` uses that the view hides."""
        declared = set(declared_names(source))
        consts = None
        try:
            consts = self.kb.env.used_constants(source, sorted(declared))
        except Exception:
            consts = None
        if consts is None:  # Lean could not say: the names in the text
            idents = set(_IDENT.findall(source)) - declared - self.stmt_consts
            idents |= {i.rsplit(".", 1)[-1] for i in idents}
            hidden = {self.target_name, *self.hidden_helpers}
            hidden |= {d.name for d in self.kb._text_used(self.node, source).values()
                       if not self.view.visible(d) and len(d.name.rsplit(".", 1)[-1]) >= 4}
            return sorted(h for h in hidden if h in idents or h.rsplit(".", 1)[-1] in idents)
        bad = set()
        for c in set().union(*consts.values()) if consts else ():
            if c in declared or c in self.stmt_consts or shared_aux(c):
                continue
            d = self.kb._node_of_constant(c)
            if d is not None and (d.id == self.target_id or not self.view.visible(d)):
                bad.add(c if d.id == self.target_id else d.name)
        return sorted(bad)

    def _submit(self, a: dict) -> ToolOutcome:
        assert self.node is not None
        proof = (a.get("proof") or "").strip()
        if not proof:
            return ToolOutcome("Empty proof.", is_error=True)
        helpers = self.kb.proof_helpers(self.node, a.get("helper_lemmas", "") or "")
        if a.get("approach"):
            self.debrief["approach"] = a["approach"]
        check = self.kb.verify_proof(self.node, proof, helpers)
        if not check.verified:
            return ToolOutcome("REJECTED -- this is not yet a proof.\n" + check.report()
                               + "\n\nKeep working: use lean_check to isolate the failing step.")
        later = self.used_later(proof_source(self.node.statement, proof, helpers))
        if later:
            self.leaks.append(", ".join(later))
            return ToolOutcome(
                "REJECTED -- Lean accepts it, but it uses " + ", ".join(f"`{x}`" for x in later)
                + ", which did not exist when this statement was first tried. Prove it "
                "without them.", is_error=True)
        self.proof = {"proof": proof, "helpers": helpers}
        return ToolOutcome(f"VERIFIED. Lean accepted the proof in {check.elapsed:.2f}s.",
                           done=True, result={"kind": "proved", "elapsed": check.elapsed})

    def _problem(self, a: dict) -> ToolOutcome:
        # No refutation is stored: every item is a proved theorem.
        self.debrief.update(approach=a.get("approach", ""), stuck_at=a.get("explanation", ""))
        return ToolOutcome("Problem report recorded.", done=True,
                           result={"kind": "problem", "problem": a.get("kind"),
                                   "explanation": a.get("explanation", "")})


def bench_context(cfg, view: TimeView, node: Node, orig: Node | None,
                  local: str = "") -> str:
    """`KnowledgeBase.prover_context` as it would have read then: the
    declarations the statement uses, other proved ones in the topic, the plan
    recorded at creation -- and no history."""
    parts: list[str] = []
    meta = orig.meta if orig else {}
    if local:
        parts.append("### Local Lean context of this target (already declared, in scope)")
        parts.append("Declarations the statement uses. They exist in the environment: "
                     "use them, do not declare them again.")
        parts.append(f"```lean\n{local}\n```")
    if meta.get("open_problem"):
        parts.append(OPEN_PROBLEM_NOTE)
    deps = [n for n in (view._s.get(i) for i in sorted(view.allowed)) if n is not None]
    if deps:
        parts.append("### Declarations this node depends on (already proved, in scope)")
        for d in deps[: cfg.max_dep_signatures]:
            if d.informal:
                parts.append(f"-- {d.informal.strip()}")
            parts.append(d.statement.strip())
            parts.append("")
    dep_ids = {d.id for d in deps}
    related = [n for n in view.search(node.topic, limit=cfg.max_retrieved_nodes)
               if n.id not in dep_ids and n.id != (orig.id if orig else "")]
    if related:
        parts.append("### Other proved declarations in this topic (also in scope)")
        parts += [f"{n.name} : {n.informal.strip()[:120]}" for n in related]
        parts.append("")
    if meta.get("plan"):
        parts += ["### Proof plan recorded when this node was created", str(meta["plan"]), ""]
    parts.append(BENCH_NOTE)
    return "\n".join(parts)


# ------------------------------------------------------------------- run
class Bench:
    def __init__(self, cfg, suite: dict, out: Path, *, system: str = "", log=print):
        from .llm import estimate_cost, make_llm

        self.cfg, self.suite, self.out, self.system, self.log = cfg, suite, out, system, log
        self.store = Store(cfg.db_path)
        self.kb = KnowledgeBase.open(cfg, self.store, log=lambda m: None)
        self.proved_at = proof_times(self.store)
        self._cost = threading.local()
        self._estimate = estimate_cost
        self.llm = make_llm(cfg, log=lambda m: None, on_usage=self._on_usage)
        self._write = threading.Lock()

    def _on_usage(self, agent: str, model: str, usage: Any) -> None:
        g = lambda k: getattr(usage, k, 0) or 0  # noqa: E731
        self._cost.usd = getattr(self._cost, "usd", 0.0) + self._estimate(
            model, g("input_tokens"), g("output_tokens"),
            g("cache_read_input_tokens"), g("cache_creation_input_tokens"))

    def statement_uses(self, node: Node) -> tuple[bool, set[str], set[str], str]:
        """Does the statement elaborate; the nodes and the constants it uses."""
        src = proof_source(node.statement, ":= by sorry", node.meta.get("helpers") or "")
        consts = self.kb.env.used_constants(src, [node.name])
        if consts is None:  # one elaboration when Lean answers, two when it does not
            r = self.kb.env.elaborate(src, allow_sorry=True)
            if not r.ok:
                return False, set(), set(), r.report(2000)
            nodes = {d.id for d in self.kb._text_used(node, src).values()}
            idents = set(_IDENT.findall(node.statement))
            return True, nodes - {node.id}, idents | {i.rsplit(".", 1)[-1] for i in idents}, ""
        names = set().union(*consts.values()) if consts else set()
        nodes = {d.id for d in (self.kb._node_of_constant(c) for c in names
                                if not shared_aux(c)) if d is not None}
        return True, nodes - {node.id}, names, ""

    def one(self, item: dict) -> dict:
        self._cost.usd = 0.0
        t0 = time.time()
        res: dict[str, Any] = {"id": item["id"], "name": item["name"],
                               "stratum": item["stratum"], "split": item["split"]}
        orig = self.store.get(item["id"])
        node = Node(id=item["id"], name=item["bench_name"], kind="theorem",
                    topic=item["topic"], informal=item["informal"],
                    statement=item["statement"], status="stated",
                    meta={**{k: v for k, v in (orig.meta if orig else {}).items()
                             if k in ("provenance", "source", "open_problem")},
                          **({"helpers": item["commands"]} if item.get("commands") else {})})
        try:
            ok, allowed, stmt_consts, why = self.statement_uses(node)
            if not ok:
                return {**res, "outcome": "invalid", "error": why[:1000],
                        "elapsed": time.time() - t0, "cost_usd": 0.0}
            # The target's own node is hidden; what its statement uses of its
            # module is allowed constant by constant (`stmt_consts`).
            view = TimeView(self.store, self.proved_at, item["cutoff_ts"], allowed - {item["id"]})
            prover = BenchProver(self.cfg, self.cfg.prover, self.llm, self.store, self.kb,
                                 Retrieval(self.kb.env, view), lambda m: None,
                                 view=view, target_id=item["id"], target_name=item["name"],
                                 stmt_consts=stmt_consts,
                                 hidden_helpers=hidden_helpers(orig, stmt_consts),
                                 system=self.system)
            local = helper_blocks((orig.meta.get("helpers") or "") if orig else "",
                                  {c.rsplit(".", 1)[-1] for c in stmt_consts} | stmt_consts)
            context = bench_context(self.cfg, view, node, orig, local)
            prover.kb = _ContextKB(self.kb, context)
            run = prover.prove(node)
            kind = (run.result or {}).get("kind") if run.ok else ""
            res.update(outcome={"proved": "proved", "decompose": "decomposed",
                                "problem": "problem", "escalate": "escalated"}.get(kind or "", "unsolved"),
                       reason="" if run.ok else run.reason[:300], turns=run.turns,
                       leaks=prover.leaks, proof=prover.proof.get("proof", "")[:20000],
                       helpers=prover.proof.get("helpers", "")[:20000],
                       approach=prover.debrief.get("approach", "")[:2000])
        except Exception as e:  # one item must not stop the run
            res.update(outcome="error", error=f"{type(e).__name__}: {e}"[:1000])
        res.update(elapsed=round(time.time() - t0, 1), cost_usd=round(getattr(self._cost, "usd", 0.0), 5))
        return res

    def run(self, items: list[dict], workers: int) -> list[dict]:
        path = self.out / "results.jsonl"
        # An item that errored (infrastructure, not the prover) runs again.
        done = {r["id"] for r in load_results(self.out) if r["outcome"] != "error"}
        todo = [it for it in items if it["id"] not in done]
        self.log(f"bench: {len(todo)} to run ({len(done)} already in {path})")
        with ThreadPoolExecutor(max_workers=workers) as ex:
            futs = {ex.submit(self.one, it): it for it in todo}
            for i, f in enumerate(as_completed(futs), 1):
                r = f.result()
                with self._write:
                    with path.open("a") as fh:
                        fh.write(json.dumps(r, ensure_ascii=False) + "\n")
                self.log(f"bench: [{i}/{len(todo)}] {r['stratum']:4} {r['outcome']:10} "
                         f"{r.get('turns', 0):3}t ${r['cost_usd']:.3f} {r['name']}")
        return load_results(self.out)


class _ContextKB:
    """The knowledge base with `prover_context` answering from the bench view."""

    def __init__(self, kb: KnowledgeBase, context: str):
        self._kb, self._context = kb, context

    def __getattr__(self, k):
        return getattr(self._kb, k)

    def prover_context(self, node: Node) -> str:
        return self._context


def copy_db(src: Path, dst: Path) -> None:
    """A consistent copy of the live database while the daemon writes to it."""
    dst.parent.mkdir(parents=True, exist_ok=True)
    tmp = dst.with_suffix(".part")
    tmp.unlink(missing_ok=True)
    s = sqlite3.connect(f"file:{src}?mode=ro", uri=True)
    d = sqlite3.connect(tmp)
    with d:
        s.backup(d)
    s.close()
    d.close()
    tmp.rename(dst)


# ---------------------------------------------------------------- report
def load_results(d: Path) -> list[dict]:
    p = d / "results.jsonl"
    rows = [json.loads(l) for l in p.read_text().splitlines() if l.strip()] if p.exists() else []
    return list({r["id"]: r for r in rows}.values())  # a rerun of an item wins


def summarize(rows: list[dict]) -> dict:
    out: dict[str, Any] = {}
    for s in ("easy", "hard", "op", "all"):
        rs = [r for r in rows if r["outcome"] != "invalid" and (s == "all" or r["stratum"] == s)]
        if not rs:
            continue
        out[s] = {"n": len(rs), "proved": sum(r["outcome"] == "proved" for r in rs),
                  "errors": sum(r["outcome"] == "error" for r in rs),
                  "cost_usd": round(sum(r.get("cost_usd", 0) for r in rs), 3),
                  "mean_turns": round(sum(r.get("turns", 0) for r in rs) / len(rs), 1)}
    out["invalid"] = sum(r["outcome"] == "invalid" for r in rows)
    out["leaks_caught"] = sum(len(r.get("leaks") or []) for r in rows)
    return out


def report(dirs: list[Path]) -> str:
    runs = {d.name: {r["id"]: r for r in load_results(d)} for d in dirs}
    lines = []
    for d in dirs:
        tag, rows = d.name, runs[d.name]
        meta = json.loads((d / "run.json").read_text()) if (d / "run.json").exists() else {}
        s = summarize(list(rows.values()))
        lines.append(f"## {tag}  ({meta.get('model', '?')}, {meta.get('suite', '?')}/{meta.get('split', '?')}, "
                     f"max_turns {meta.get('max_turns', '?')})")
        for k in ("easy", "hard", "op", "all"):
            if k in s:
                v = s[k]
                lines.append(f"  {k:5} {v['proved']:3}/{v['n']:<3} proved  ${v['cost_usd']:.2f}  "
                             f"{v['mean_turns']} turns avg  {v['errors']} errors")
        lines.append(f"  invalid statements {s['invalid']}, leaks caught {s['leaks_caught']}")
    if len(runs) >= 2:
        (a, ra), (b, rb) = list(runs.items())[:2]
        both = [i for i in ra if i in rb and "invalid" not in (ra[i]["outcome"], rb[i]["outcome"])]
        pa = {i for i in both if ra[i]["outcome"] == "proved"}
        pb = {i for i in both if rb[i]["outcome"] == "proved"}
        lines.append(f"\n## {a} vs {b} on {len(both)} common items")
        lines.append(f"  both {len(pa & pb)}, only {a} {len(pa - pb)}, only {b} {len(pb - pa)}, "
                     f"neither {len(both) - len(pa | pb)}")
        n = len(pa ^ pb)
        if n:
            # exact two-sided sign test on the discordant items
            from math import comb
            k = min(len(pa - pb), len(pb - pa))
            p = min(1.0, 2 * sum(comb(n, j) for j in range(k + 1)) / 2 ** n)
            lines.append(f"  sign test on the {n} discordant items: p = {p:.3f}")
    return "\n".join(lines)


def start(cfg, suite_name: str, *, split: str, tag: str, workers: int, limit: int | None,
          stratum: str | None, system_file: str | None, keep_db: bool, log=print) -> dict:
    suite = json.loads(suite_path(cfg, suite_name).read_text())
    items = [it for it in suite["items"] if split == "all" or it["split"] == split]
    if stratum:
        items = [it for it in items if it["stratum"] == stratum]
    if limit:
        items = items[:limit]
    out = run_dir(cfg, tag)
    out.mkdir(parents=True, exist_ok=True)
    system = Path(system_file).read_text() if system_file else ""
    meta = {"suite": suite["name"], "split": split, "stratum": stratum, "n": len(items),
            "model": cfg.prover.model, "provider": getattr(cfg, "provider", ""),
            "max_turns": cfg.prover_max_turns, "system_file": system_file or "",
            "started": time.strftime("%Y-%m-%d %H:%M")}
    (out / "run.json").write_text(json.dumps(meta, indent=1) + "\n")
    live = Path(cfg.db_path)
    copy = out / "kb.sqlite3"
    if not copy.exists():
        log(f"bench: copying {live} -> {copy}")
        copy_db(live, copy)
    cfg.db_path = copy
    cfg.workers = workers  # the REPL pool
    cfg.memory_recall = False
    cfg.claude_code = False
    try:
        rows = Bench(cfg, suite, out, system=system, log=log).run(items, workers)
    finally:
        if not keep_db:
            copy.unlink(missing_ok=True)
    s = summarize(rows)
    (out / "summary.json").write_text(json.dumps({**meta, **s}, indent=1) + "\n")
    return s
