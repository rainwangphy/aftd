"""Long computations: searches that outlive the session that set them up.

A campaign's searches (SAT, ILP, exhaustive enumeration) can need hours on
many cores; run inside a Codex session they held it, and stopped with it
(2 November: four EFX searches timed out at the session's minutes). Now a
session queues one -- `aftd compute script.py --long HOURS` -- and goes on;
the scheduler starts queued jobs in the background (scripts/jobs.sh,
`aftd jobs run`), at most `long_compute_parallel` at once, in the same
sandbox as every computation, niced; a finished job is recorded as an
experiment like any other, and the next session reads it with
`aftd jobs list --about NAME`.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path

SCHEMA = """
CREATE TABLE IF NOT EXISTS jobs (
    id          INTEGER PRIMARY KEY AUTOINCREMENT,
    status      TEXT NOT NULL DEFAULT 'queued',  -- queued | running | done | failed
    about       TEXT NOT NULL DEFAULT '',
    question    TEXT NOT NULL,
    agent       TEXT NOT NULL DEFAULT '',
    hours       REAL NOT NULL,
    threads     INTEGER NOT NULL,
    created_at  REAL NOT NULL,
    started_at  REAL NOT NULL DEFAULT 0,
    finished_at REAL NOT NULL DEFAULT 0,
    pid         INTEGER NOT NULL DEFAULT 0,
    experiment  INTEGER NOT NULL DEFAULT 0,
    meta        TEXT NOT NULL DEFAULT '{}'   -- code, sage, topic, thread, channel, tail of the output
);
"""


@dataclass
class Job:
    id: int
    status: str
    about: str
    question: str
    agent: str
    hours: float
    threads: int
    created_at: float
    started_at: float = 0.0
    finished_at: float = 0.0
    pid: int = 0
    experiment: int = 0
    meta: dict = field(default_factory=dict)

    @property
    def ref(self) -> str:
        return f"J-{self.id}"

    def one_line(self, now: float | None = None) -> str:
        now = time.time() if now is None else now
        when = {"queued": f"queued {(now - self.created_at) / 3600:.1f} h ago",
                "running": f"running {(now - self.started_at) / 3600:.1f} of {self.hours:g} h",
                }.get(self.status, f"{self.status} after {(self.finished_at - self.started_at) / 3600:.1f} h"
                      + (f", experiment {self.experiment}" if self.experiment else ""))
        return f"{self.ref} [{when}] {self.about or '-'}: {self.question[:120]}"


class Jobs:
    @property
    def conn(self):  # the calling thread's connection (`Store.conn`)
        return self.store.conn

    def __init__(self, store):
        self.store = store
        with store.tx() as c:
            c.executescript(SCHEMA)

    def _row(self, r) -> Job:
        d = dict(zip([c[0] for c in self.conn.execute("SELECT * FROM jobs LIMIT 0").description], r))
        d["meta"] = json.loads(d.get("meta") or "{}")
        return Job(**d)

    def get(self, ref: int | str) -> Job | None:
        try:
            jid = int(str(ref).upper().removeprefix("J-"))
        except ValueError:
            return None
        r = self.conn.execute("SELECT * FROM jobs WHERE id=?", (jid,)).fetchone()
        return self._row(r) if r else None

    def all(self, status: str | None = None, about: str = "") -> list[Job]:
        q, a = "SELECT * FROM jobs WHERE 1=1", []
        if status:
            q, a = q + " AND status=?", a + [status]
        if about:
            q, a = q + " AND about=?", a + [about]
        return [self._row(r) for r in self.conn.execute(q + " ORDER BY id", a)]

    def queue(self, *, code: str, question: str, hours: float, threads: int, about: str = "",
              agent: str = "", **meta) -> Job:
        with self.store.tx() as c:
            cur = c.execute("INSERT INTO jobs (about, question, agent, hours, threads, created_at, "
                            "meta) VALUES (?,?,?,?,?,?,?)",
                            (about, question, agent, hours, threads, time.time(),
                             json.dumps(dict(meta, code=code))))
        return self.get(cur.lastrowid)

    def set(self, job: Job, **fields) -> None:
        if "meta" in fields:
            fields["meta"] = json.dumps(fields["meta"])
        cols = ", ".join(f"{k}=?" for k in fields)
        with self.store.tx() as c:
            c.execute(f"UPDATE jobs SET {cols} WHERE id=?", (*fields.values(), job.id))


def _alive(pid: int) -> bool:
    try:
        result = subprocess.run(["ps", "-p", str(pid), "-o", "pid="],
                                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                                timeout=5, check=False)
    except (OSError, subprocess.TimeoutExpired):
        return True  # An unavailable process check does not prove the job died.
    return result.returncode != 1  # ps uses 1 when no process matched.


def run_due(cfg, store, now: float | None = None, launch=None) -> list[str]:
    """Start queued jobs while fewer than `long_compute_parallel` run. A
    running job whose process is gone is marked failed. Returns the refs
    started. `launch(job)` starts one (default: a detached `aftd jobs exec`)."""
    jobs = Jobs(store)
    for j in jobs.all("running"):
        if j.pid and not _alive(j.pid):
            jobs.set(j, status="failed", finished_at=time.time(),
                     meta=dict(j.meta, error="its process ended without recording a result"))
    running = len(jobs.all("running"))
    started = []
    for j in jobs.all("queued"):
        if running >= cfg.long_compute_parallel:
            break
        pid = (launch or _launch)(cfg, j)
        jobs.set(j, status="running", started_at=time.time(), pid=pid)
        running += 1
        started.append(j.ref)
    return started


def _launch(cfg, job: Job) -> int:
    log = Path(cfg.log_dir) / f"jobs-{time.strftime('%Y-%m-%d')}.log"
    with open(log, "a") as out:
        p = subprocess.Popen(["nice", "-n", "19", sys.executable, "-m", "aftd", "jobs", "exec", job.ref],
                             cwd=cfg.root, stdout=out, stderr=subprocess.STDOUT,
                             stdin=subprocess.DEVNULL, start_new_session=True)
    return p.pid


def execute(cfg, store, ref: str) -> Job | None:
    """Run one job to its end in this process and record it as an experiment."""
    from ..sandbox import Engine, _clip, engine, run_python
    from .memory import Memory

    jobs = Jobs(store)
    j = jobs.get(ref)
    if j is None:
        return None
    jobs.set(j, status="running", pid=os.getpid(), started_at=j.started_at or time.time())
    m = j.meta
    eng = engine(cfg, "sage" if m.get("sage") else "python", j.hours * 3600)
    if not isinstance(eng, Engine):
        jobs.set(j, status="failed", finished_at=time.time(), meta=dict(m, error=str(eng)))
        return jobs.get(j.id)
    res = run_python(m["code"], python=eng.python, mem_mb=cfg.long_compute_mem_mb,
                     timeout=eng.timeout, threads=j.threads, sage=eng.sage)
    out = res.report(limit=20000)
    aid = Memory(cfg, store).record_attempt(
        kind="experiment", outcome="ok" if res.ok else "error", name=j.about,
        agent=j.agent, channel=m.get("channel", "computation"), approach=j.question,
        elapsed=res.elapsed,
        meta={"language": eng.name, "code": m["code"][:8000], "output": _clip(out, 7800),
              "topic": m.get("topic", ""), "job": j.ref, "hours": j.hours, "threads": j.threads,
              **({"thread": m["thread"]} if m.get("thread") else {})})
    jobs.set(j, status="done" if res.ok else "failed", finished_at=time.time(), experiment=aid,
             meta=dict(m, tail=out[-3000:], timed_out=bool(res.timed_out)))
    return jobs.get(j.id)
