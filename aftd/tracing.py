"""Proof traces, taken by Lean alone: `aftd trace`.

The Interpreter re-elaborates every proof it explains with the REPL's
`allTactics` and `infotree` options, and keeps what Lean reported -- each
tactic with the goals before and after it (`agents/interpreter.py`,
`trace_record`). The site turns that into a proof stepper, the infoview a
reader without Lean installed never sees.

Theorems explained before the trace was kept, and theorems never explained,
have none. This takes it for them without asking any model: only Lean runs,
so it costs nothing but time. A trace is written as soon as it is taken, and
a theorem whose stored trace still matches its source is skipped, so an
interrupted run picks up where it stopped. A proof that does not re-elaborate
is recorded as such and not tried again unless asked (`--retry-failed`).

Where the environment comes from (`--env`):

    compiled  `lake build AFTD`, then each worker's REPL imports the compiled
              knowledge base -- the daily explain step's way, and the only
              sensible one for thousands of theorems. Needs the built
              `.lake/build` of a checkout that has been running.
    closure   each worker replays, from `import Mathlib`, just the proved
              declarations its theorems depend on (their ancestors, in replay
              order). Nothing is built; for a handful of theorems, or a
              checkout with no build.
    auto      compiled when the knowledge base has been built here before
              (`AFTD.olean` exists), closure otherwise.
"""

from __future__ import annotations

import statistics
import threading
import time
from copy import copy
from dataclasses import dataclass, field
from typing import Callable, Sequence

from .agents.interpreter import Interpreter, interpretable, save_trace, source_hash
from .config import Config
from .kb import Node, Store


@dataclass
class TraceRun:
    done: list[tuple[str, int, float]] = field(default_factory=list)  # name, steps, s
    failed: list[tuple[str, str]] = field(default_factory=list)  # name, why
    skipped: int = 0
    env: str = ""
    startup: list[float] = field(default_factory=list)  # per worker, s
    wall: float = 0.0

    def summary(self) -> str:
        times = [t for _, _, t in self.done]
        term = sum(1 for _, why in self.failed if why.startswith("no tactics"))
        lines = [
            f"{len(self.done)} traced, {term} term-mode (no tactics to step through), "
            f"{len(self.failed) - term} did not re-elaborate, "
            f"{self.skipped} already had a current trace  [env: {self.env}, "
            f"{self.wall:.0f}s wall]"
        ]
        if self.startup:
            lines.append(
                "environment ready in "
                + ", ".join(f"{t:.0f}s" for t in self.startup)
                + " (per worker)"
            )
        if times:
            lines.append(
                f"per theorem: mean {statistics.mean(times):.2f}s, median "
                f"{statistics.median(times):.2f}s, max {max(times):.1f}s; "
                f"steps: mean {statistics.mean(s for _, s, _ in self.done):.1f}"
            )
        return "\n".join(lines)


def select(
    store: Store,
    names: Sequence[str] = (),
    *,
    redo: bool = False,
    retry_failed: bool = False,
    domains: Sequence[str] | None = None,
    limit: int | None = None,
) -> tuple[list[Node], int]:
    """The proved theorems to trace, in replay order, and how many were
    skipped for already having a trace of their current source."""
    order = [n for n in store.proved_in_order() if interpretable(n)]
    if names:
        want = set(names)
        missing = want - {n.name for n in order}
        if missing:
            raise ValueError(
                "not a proved theorem with a proof: " + ", ".join(sorted(missing))
            )
        order = [n for n in order if n.name in want]
    elif domains:
        keep = set(domains)
        order = [n for n in order if store.domain_of_node(n.name) in keep]
    have = store.trace_hashes()
    todo, skipped = [], 0
    for n in order:
        h = have.get(n.id)
        if not redo and h and h[0] == source_hash(n.source()) and (h[1] or not retry_failed):
            skipped += 1
            continue
        todo.append(n)
    if limit:
        todo = todo[:limit]
    return todo, skipped


def closure_log(store: Store, targets: Sequence[Node]) -> list[tuple[str, str]]:
    """The replay log restricted to what `targets` stand on: their ancestors
    among the proved nodes, in replay order. The targets themselves are left
    out -- the Interpreter elaborates its copy of each in a namespace, and the
    original does not have to be there."""
    preds: dict[str, list[str]] = {}
    for r in store.conn.execute("SELECT src, dst FROM edges"):
        preds.setdefault(r["dst"], []).append(r["src"])
    need: set[str] = set()
    stack = [t.id for t in targets]
    while stack:
        for p in preds.get(stack.pop(), ()):
            if p not in need:
                need.add(p)
                stack.append(p)
    return [(n.id, n.source()) for n in store.proved_in_order() if n.id in need]


def compiled_ready(cfg: Config) -> bool:
    """Whether this checkout has built the knowledge base before."""
    return (cfg.lean_dir / ".lake" / "build" / "lib" / "lean" / "AFTD.olean").exists()


def build_compiled(cfg: Config, store: Store, log: Callable[[str], None]) -> bool:
    """`lake build AFTD` over every proved node (what the daily explain step
    does before it imports the knowledge base): usually quick, since each
    module was built when its proof was accepted."""
    from .lean import LeanEnv

    env = LeanEnv(cfg, log=log, domain_of=store.domain_of_node)
    try:
        env.ensure_ready()
        env.regenerate_root([n.name for n in store.nodes(status="proved")])
        t0 = time.time()
        ok, out = env.lake_build(["AFTD"], timeout=cfg.explain_build_timeout)
        log(f"trace: `lake build AFTD` {'passed' if ok else 'failed'} in {time.time() - t0:.0f}s")
        if not ok:
            log(out[-1500:])
        return ok
    except Exception as e:
        log(f"trace: `lake build AFTD` failed: {type(e).__name__}: {e}")
        return False
    finally:
        env.shutdown()


def run(
    cfg: Config,
    todo: Sequence[Node],
    *,
    env_mode: str = "auto",
    workers: int = 1,
    log: Callable[[str], None] = print,
) -> TraceRun:
    """Trace `todo`, `workers` REPLs at a time. Each trace is stored the
    moment it is taken."""
    from .lean import LeanEnv

    res = TraceRun(skipped=0)
    if not todo:
        return res
    t_start = time.time()
    store0 = Store(cfg.db_path)
    mode = env_mode
    if mode == "auto":
        mode = "compiled" if compiled_ready(cfg) else "closure"
    if mode == "compiled" and not build_compiled(cfg, store0, log):
        log("trace: the compiled knowledge base did not build; replaying closures instead")
        mode = "closure"
    res.env = mode
    workers = max(1, min(workers, len(todo)))

    # compiled: one shared queue. closure: contiguous shares of the replay
    # order, so each worker's closure is as small as it can be.
    lock = threading.Lock()
    queue = list(todo)
    shares: list[list[Node]] = []
    if mode == "closure":
        k = -(-len(todo) // workers)
        shares = [list(todo[i : i + k]) for i in range(0, len(todo), k)]
        workers = len(shares)
    envs: list = []
    stop = threading.Event()

    def take(share: list[Node] | None) -> Node | None:
        with lock:
            src = share if share is not None else queue
            return src.pop(0) if src and not stop.is_set() else None

    def worker(i: int) -> None:
        store = Store(cfg.db_path)
        wcfg = copy(cfg)
        wcfg.workers = 1
        share = shares[i] if mode == "closure" else None
        applied: list[tuple[str, str]] = []
        if mode == "compiled":
            wcfg.prelude_imports = ["AFTD"]
        env = LeanEnv(wcfg, committed_log=lambda: applied, log=log,
                      domain_of=store.domain_of_node)
        with lock:
            envs.append(env)
        try:
            env.ensure_ready()
            t0 = time.time()
            session = env.pool.acquire()  # starts the REPL: the imports
            try:
                if mode == "closure":
                    entries = closure_log(store, share)
                    log(f"trace[{i}]: replaying {len(entries)} declaration(s) "
                        f"that {len(share)} theorem(s) depend on")
                    for node_id, src in entries:
                        if stop.is_set():
                            return
                        r = session.commit(node_id, src, timeout=cfg.commit_timeout)
                        if r.has_error:
                            # Its dependents fail on their own, and say so.
                            log(f"trace[{i}]: replaying {node_id} failed; going on without it")
                    applied[:] = session.applied
            finally:
                env.pool.release(session)
            with lock:
                res.startup.append(time.time() - t0)
            log(f"trace[{i}]: environment ready in {time.time() - t0:.0f}s")
            interp = Interpreter(wcfg, None, store, env=env, log=lambda m: None)
            while (n := take(share)) is not None:
                cur = store.get(n.id) or n
                interp.trace(cur.source())
                save_trace(store, cur, interp)
                with lock:
                    if interp.last_trace:
                        res.done.append((cur.name, len(interp.last_trace),
                                         interp.last_trace_elapsed))
                        k = len(res.done) + len(res.failed)
                        log(f"[{k}/{len(todo)}] {cur.name}: {len(interp.last_trace)} "
                            f"tactic(s) in {interp.last_trace_elapsed:.1f}s")
                    else:
                        res.failed.append((cur.name, interp.last_trace_error))
                        k = len(res.done) + len(res.failed)
                        log(f"[{k}/{len(todo)}] {cur.name}: no trace -- "
                            f"{interp.last_trace_error[:160]}")
        except Exception as e:
            log(f"trace[{i}]: stopped: {type(e).__name__}: {e}")
        finally:
            env.shutdown()
            store.close()

    threads = [threading.Thread(target=worker, args=(i,), daemon=True)
               for i in range(workers)]
    try:
        for t in threads:
            t.start()
        for t in threads:
            while t.is_alive():
                t.join(timeout=1.0)
    except KeyboardInterrupt:
        # A REPL holds gigabytes: never leave one behind.
        stop.set()
        log("trace: interrupted; stopping the REPLs (what is traced is kept)")
        with lock:
            for env in envs:
                env.shutdown()
        raise
    finally:
        store0.close()
        res.wall = time.time() - t_start
    return res
