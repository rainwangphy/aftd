"""A pool of persistent Lean 4 REPL processes.

`import Mathlib` costs ~90s in a fresh `lake env lean` process, which would make
an iterative prove-read-error-retry loop unusable. The REPL pays that once and
then elaborates a declaration in ~10ms.

Each session keeps two environment ids:

    base_env  after `import Mathlib` (plus any configured extra imports)
    kb_env    base_env with every *proved* knowledge-base declaration applied,
              in topological order

Checking a candidate proof runs it against `kb_env` and throws the resulting
environment away. Proving something for real `commit`s it, advancing `kb_env` --
so the knowledge base accumulates inside the live process and is never
re-imported.

A fresh session does not replay the whole knowledge base declaration by
declaration (with a few thousand of them, most of an hour): it imports the
modules `lake build` compiled from them, with Mathlib, and replays only what
has no compiled module yet (`preload`).
"""

from __future__ import annotations

import json
import os
import queue
import subprocess
import threading
import time
import weakref
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Sequence

from .source import private_name_collisions, rename_replay_private_names

REPL_REL = Path(".lake/repl/.lake/build/bin/repl")


class ReplError(RuntimeError):
    pass


class ReplTimeout(ReplError):
    pass


def _children(pid: int) -> list[int]:
    """The direct children of `pid`, forked by any of its threads (Linux /proc;
    empty elsewhere). `lake env` forks the REPL from a worker thread, so
    reading only the main thread's `children` found nothing, and `stop`
    killed `lake` alone: every restart orphaned a 10-30 GB REPL (2026-11-06)."""
    out: list[int] = []
    try:
        tids = os.listdir(f"/proc/{pid}/task")
    except OSError:
        return []
    for tid in tids:
        try:
            with open(f"/proc/{pid}/task/{tid}/children") as f:
                out += [int(c) for c in f.read().split()]
        except OSError:
            pass
    return out


@dataclass
class ReplResponse:
    messages: list[dict[str, Any]] = field(default_factory=list)
    sorries: list[dict[str, Any]] = field(default_factory=list)
    env: int | None = None
    error: str | None = None
    # Every tactic with the goals it faced, when asked for with `allTactics`.
    tactics: list[dict[str, Any]] = field(default_factory=list)
    # The elaborator's info trees, when asked for with `infotree` ("original":
    # tactic nodes written in the source, each with its goals before *and*
    # after -- what an infoview shows).
    infotree: list[Any] = field(default_factory=list)

    @property
    def has_error(self) -> bool:
        return self.error is not None or any(
            m.get("severity") == "error" for m in self.messages
        )


class ReplSession:
    """One `repl` subprocess. Not thread-safe; use one per worker."""

    def __init__(
        self,
        lean_dir: Path,
        *,
        prelude_imports: Sequence[str] = ("Mathlib",),
        startup_timeout: int = 900,
        max_heartbeats: int = 1_000_000,
        max_rec_depth: int = 4000,
        lean_options: dict | None = None,
        log=None,
        preload=None,
        preload_failed=None,
        lean_path: Sequence[str] = (),
    ):
        self.lean_dir = Path(lean_dir)
        # () -> (log entries, modules): a prefix of the replay log, compiled,
        # to import at start instead of replaying.
        self.preload = preload
        # () -> bool, when importing what `preload` gave failed: True if
        # `preload` now gives something else to try (the module-by-module
        # import after the bundles), False to replay everything.
        self.preload_failed = preload_failed
        # Directories searched before lake's own for imported modules (the
        # preload bundles, aftd/lean/bundles.py).
        self.lean_path = [str(p) for p in lean_path]
        self.prelude_imports = list(prelude_imports)
        self.startup_timeout = startup_timeout
        self.max_heartbeats = max_heartbeats
        self.max_rec_depth = max_rec_depth
        self.lean_options = dict(lean_options or {})
        self.log = log or (lambda *a, **k: None)

        self.proc: subprocess.Popen | None = None
        self._q: queue.Queue[str | None] = queue.Queue()
        self._reader: threading.Thread | None = None
        self._stderr: list[str] = []
        self.base_env: int | None = None
        self.kb_env: int | None = None
        # (node id, source) for every declaration committed, in order. The
        # source is kept, not just the id: a node edited in place -- renamed,
        # restated -- keeps its id, and comparing ids alone would leave this
        # session holding the declaration as it used to read.
        self.applied: list[tuple[str, str]] = []
        self.generation = 0  # bumped on every respawn
        self.started_at = 0.0
        self.baseline_gb = 0.0

    def rss_gb(self) -> float:
        """Resident memory of the REPL process (the `lake env` child), in GB."""
        if not self.alive:
            return 0.0
        kb = 0
        for pid in _children(self.proc.pid) or [self.proc.pid]:
            try:
                with open(f"/proc/{pid}/status") as f:
                    for line in f:
                        if line.startswith("VmRSS:"):
                            kb += int(line.split()[1])
            except OSError:
                pass
        return kb / 1048576

    # ------------------------------------------------------------ lifecycle
    @property
    def alive(self) -> bool:
        return self.proc is not None and self.proc.poll() is None

    def start(self, *, replay_all: bool = False) -> None:
        binary = self.lean_dir / REPL_REL
        if not binary.exists():
            raise ReplError(
                f"Lean REPL not built at {binary}. Run scripts/setup_lean.sh."
            )
        env = dict(os.environ)
        env.setdefault("LEAN_NUM_THREADS", "4")
        if self.lean_path:
            env["LEAN_PATH"] = os.pathsep.join([*self.lean_path, *filter(None, [env.get("LEAN_PATH")])])
        self.proc = subprocess.Popen(
            ["lake", "env", str(REPL_REL)],
            cwd=self.lean_dir,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            bufsize=1,
            env=env,
        )
        self._q = queue.Queue()
        self._stderr = []
        # Bind the queue and the process to the pump threads. A restarted
        # session installs a new queue, but a pump thread left over from the
        # killed process resolves `self._q` at put time -- so its trailing
        # output would land in the *new* session's queue and be read as the
        # answer to the new session's first command. That is how a fresh
        # `import Mathlib` "completes" in 0.0s with someone else's env id,
        # after which every declaration is committed onto the wrong
        # environment chain.
        self._reader = threading.Thread(
            target=self._pump, args=(self.proc, self._q), daemon=True
        )
        self._reader.start()
        threading.Thread(
            target=self._pump_err, args=(self.proc, self._stderr), daemon=True
        ).start()

        applied: list[tuple[str, str]] = []
        compiled: list[str] = []
        if self.preload and not replay_all:
            try:
                applied, compiled = self.preload()
            except Exception as e:  # never worse than replaying
                self.log(f"repl: no compiled knowledge base ({type(e).__name__}: {e})")
                applied, compiled = [], []
        header = "\n".join(f"import {m}" for m in dict.fromkeys([*self.prelude_imports, *compiled]))
        opts = {
            "maxHeartbeats": str(self.max_heartbeats),
            "maxRecDepth": str(self.max_rec_depth),
            **self.lean_options,
        }
        header += "".join(f"\nset_option {k} {v}" for k, v in opts.items())
        t0 = time.time()
        r = self._send({"cmd": header, "env": None}, timeout=self.startup_timeout)
        if (r.env is None or r.has_error) and compiled:
            self.log(f"repl: importing the compiled knowledge base failed; replaying it instead: "
                     f"{r.error or [m.get('data') for m in r.messages][:3]}")
            self.stop()
            retry = False
            if self.preload_failed:
                try:
                    retry = bool(self.preload_failed())
                except Exception:
                    retry = False
            return self.start(replay_all=not retry)
        if r.env is None:
            raise ReplError(f"REPL failed to import prelude: {r.error or r.messages}")
        self.base_env = self.kb_env = r.env
        self.applied = list(applied)
        self.generation += 1
        self.started_at = time.time()
        self.baseline_gb = 0.0  # set at the first acquire, after the caller's sync
        self.log(f"repl: prelude loaded in {time.time() - t0:.1f}s (env={r.env})"
                 + (f", with {len(compiled)} compiled knowledge-base modules" if compiled else ""))

    def stop(self) -> None:
        if self.proc and self.proc.poll() is None:
            # `lake env` runs the REPL as its child, so killing `lake` alone
            # orphans the REPL -- still elaborating, holding ~20 GB.
            for pid in [*_children(self.proc.pid), self.proc.pid]:
                try:
                    os.kill(pid, 9)
                except Exception:
                    pass
        self.proc = None
        self.base_env = self.kb_env = None
        self.applied = []

    def restart(self) -> None:
        self.stop()
        self.start()

    def _pump(self, proc: subprocess.Popen, q: "queue.Queue") -> None:
        assert proc.stdout
        try:
            for line in proc.stdout:
                q.put(line)
        finally:
            q.put(None)

    def _pump_err(self, proc: subprocess.Popen, buf: list[str]) -> None:
        assert proc.stderr
        for line in proc.stderr:
            buf.append(line)
            del buf[:-200]

    # ------------------------------------------------------------- protocol
    def _send(self, payload: dict[str, Any], timeout: int) -> ReplResponse:
        if not self.alive:
            raise ReplError("REPL process is not running")
        assert self.proc and self.proc.stdin
        # Drain anything stale before writing.
        while True:
            try:
                self._q.get_nowait()
            except queue.Empty:
                break
        try:
            self.proc.stdin.write(json.dumps(payload) + "\n\n")
            self.proc.stdin.flush()
        except (BrokenPipeError, ValueError) as e:
            raise ReplError(f"REPL stdin closed: {e}") from e

        deadline = time.time() + timeout
        buf: list[str] = []
        while True:
            remaining = deadline - time.time()
            if remaining <= 0:
                raise ReplTimeout(f"REPL did not answer within {timeout}s")
            try:
                line = self._q.get(timeout=min(remaining, 1.0))
            except queue.Empty:
                if not self.alive:
                    raise ReplError("REPL died: " + "".join(self._stderr[-20:]))
                continue
            if line is None:
                raise ReplError("REPL closed stdout: " + "".join(self._stderr[-20:]))
            if line.strip() == "":
                if buf:
                    break
                continue
            buf.append(line)
        text = "".join(buf)
        try:
            obj = json.loads(text)
        except json.JSONDecodeError:
            return ReplResponse(error=f"unparseable REPL output: {text[:800]}")
        if "message" in obj and "env" not in obj:
            return ReplResponse(error=str(obj["message"]))
        return ReplResponse(
            messages=obj.get("messages", []) or [],
            sorries=obj.get("sorries", []) or [],
            env=obj.get("env"),
            tactics=obj.get("tactics", []) or [],
            infotree=obj.get("infotree", []) or [],
        )

    # ------------------------------------------------------------ interface
    def run(
        self,
        source: str,
        *,
        env: int | None = None,
        timeout: int = 180,
        all_tactics: bool = False,
        infotree: str | None = None,
    ) -> ReplResponse:
        """Elaborate `source`; returns the response with a fresh env id.

        `all_tactics` also returns every tactic with the goal state it ran
        against -- what Lean itself saw at each step of the proof. `infotree`
        ("original", "tactics", ...) also returns the info trees, whose tactic
        nodes carry the goals after each tactic as well.
        """
        if not self.alive:
            self.start()
        target = self.kb_env if env is None else env
        payload: dict[str, Any] = {"cmd": source, "env": target}
        if all_tactics:
            payload["allTactics"] = True
        if infotree:
            payload["infotree"] = infotree
        return self._send(payload, timeout=timeout)

    def commit(self, node_id: str, source: str, *, timeout: int = 600) -> ReplResponse:
        """Apply a proved declaration so later checks can use it.

        It goes in as a section of its own, so what it scopes -- `open`,
        `variable`, `set_option`, local notation -- ends with it, as its module
        ends for `lake build`. Otherwise one node's `open Finset` stays in force
        for every check after it, and a name that is unambiguous in its own
        module (`expect`) is ambiguous here."""
        replay = source
        renamed: set[str] = set()
        while True:
            r = self.run(f"section\n{replay}\nend", timeout=timeout)
            if not r.has_error:
                break
            clashes = private_name_collisions(str(m.get("data", "")) for m in r.messages
                                              if m.get("severity") == "error") - renamed
            revised = rename_replay_private_names(replay, clashes, node_id)
            if revised == replay:
                break
            renamed |= clashes
            replay = revised
            self.log(f"repl: disambiguating private helpers for {node_id}: {', '.join(sorted(clashes))}")
        if r.has_error or r.env is None:
            return r
        self.kb_env = r.env
        self.applied.append((node_id, source))
        return r

    def sync(self, committed: Sequence[tuple[str, str]], timeout: int = 600) -> int:
        """Bring `kb_env` up to date with the ordered (node_id, source) log.

        Returns the number of declarations applied. If the log diverges from what
        this session already applied (e.g. a node was retracted), the session is
        restarted and the whole log replayed.

        A log that only gained entries in the middle -- the agents proved a
        node while a batch's queued nodes sit at the end -- is no divergence:
        what is applied elaborated without the new entries, so they go on top.
        """
        if list(committed[: len(self.applied)]) == self.applied:
            pending = committed[len(self.applied) :]
        elif set(self.applied) <= set(committed):
            have = set(self.applied)
            pending = [e for e in committed if e not in have]
        else:
            self.log("repl: committed log diverged; restarting session")
            self.restart()
            pending = committed[len(self.applied) :]
        n = 0
        for node_id, source in pending:
            try:
                r = self.commit(node_id, source, timeout=timeout)
            except ReplTimeout:
                # Name the node: the session is restarted and replays into the
                # same node again, and on 2026-12-09 every REPL looped there
                # for hours with nothing in the log to say where.
                self.log(f"repl: replaying proved node {node_id} did not finish within {timeout}s")
                raise
            if r.has_error:
                # A previously verified node no longer elaborates: refuse to
                # silently continue on a broken environment.
                raise ReplError(
                    f"replaying proved node {node_id} failed: "
                    f"{[m.get('data') for m in r.messages][:3]}"
                )
            n += 1
        return n


_POOLS: "weakref.WeakSet[ReplPool]" = weakref.WeakSet()


def stop_idle_sessions(log=None) -> float:
    """Stop the idle REPLs of every pool in this process; returns the GB freed.
    For a lane about to wait for hours (DeepSeek peak): an idle REPL holds
    12-30 GB. Starting one again imports the compiled KB in ~11 s but then
    replays what was committed since, which took 17+ min on 2026-11-06."""
    freed = sum(p.stop_idle() for p in list(_POOLS))
    if freed and log:
        log(f"repl: stopped idle sessions while waiting ({freed:.1f} GB freed)")
    return freed


class ReplPool:
    """A bounded pool of `ReplSession`s, one per concurrent worker."""

    def __init__(self, lean_dir: Path, size: int = 1, log=None,
                 max_growth_gb: float = 0, max_age_h: float = 0, **session_kwargs):
        self.lean_dir = Path(lean_dir)
        # Recycle an idle session past either limit (0 = off): the REPL keeps
        # every environment it has built, so it only grows. Growth is counted
        # from the session's own size after its first sync, not as an absolute
        # size: a fresh session that has replayed the committed log is already
        # ~17 GB (2026-11-06), and an absolute 16 GB recycled it on every acquire.
        self.max_growth_gb = max_growth_gb
        self.max_age_h = max_age_h
        _POOLS.add(self)
        self.size = max(1, size)
        self.log = log or (lambda *a, **k: None)
        self._kwargs = session_kwargs
        self._free: queue.LifoQueue[ReplSession] = queue.LifoQueue()
        self._all: list[ReplSession] = []
        self._lock = threading.Lock()

    def _spawn(self) -> ReplSession:
        s = ReplSession(self.lean_dir, log=self.log, **self._kwargs)
        try:
            s.start()
        except Exception:
            s.stop()
            raise
        self._all.append(s)
        return s

    def acquire(self, timeout: float | None = None) -> ReplSession:
        with self._lock:
            if len(self._all) < self.size and self._free.empty():
                return self._spawn()
        session = self._free.get(timeout=timeout)
        try:
            self._recycle(session)
        except Exception:
            session.stop()
            self._free.put(session)
            raise
        return session

    def stop_idle(self) -> float:
        """Stop the sessions nobody holds; `acquire` starts them again."""
        idle: list[ReplSession] = []
        while True:
            try:
                idle.append(self._free.get_nowait())
            except queue.Empty:
                break
        freed = 0.0
        for s in idle:
            freed += s.rss_gb()
            s.stop()
            self._free.put(s)
        return freed

    def _recycle(self, session: ReplSession) -> None:
        if not session.alive:
            # Stopped while idle (stop_idle) or died: start it again here,
            # so callers get a running session as before.
            session.start()
            return
        rss = session.rss_gb()
        if not session.baseline_gb:
            session.baseline_gb = rss  # first acquire since start: synced once
            return
        age = (time.time() - session.started_at) / 3600
        grown = rss - session.baseline_gb
        if (self.max_growth_gb and grown > self.max_growth_gb) or (
            self.max_age_h and age > self.max_age_h
        ):
            self.log(f"repl: recycling session ({rss:.1f} GB, +{grown:.1f} GB "
                     f"since its first sync, up {age:.1f} h)")
            try:
                session.restart()  # callers sync() the committed log afterwards
            except Exception as e:
                self.log(f"repl: recycle failed ({e}); the next command restarts it")

    def release(self, session: ReplSession) -> None:
        self._free.put(session)

    def shutdown(self) -> None:
        for s in self._all:
            s.stop()
        self._all.clear()
