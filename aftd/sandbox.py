"""Python for computing, in a sandbox: no network, no secrets, bounded time and memory.

Every finding worth having here started from a computation -- an exhaustive
search over small graphs, a counterexample hunt, an exact value for small n --
and Lean's `#eval` is too slow for most of them. So agents may run Python with
the numerical, symbolic and combinatorial libraries of a separate environment
(`Config.compute_python`: SymPy, NumPy/SciPy, NetworkX, PySAT, Z3, OR-Tools,
PARI through cypari2, nauty's `geng`), and, when `Config.compute_sage_python`
names one, SageMath from an environment of its own (engine "sage"). What it
computes is evidence, never a result: a claim it supports is still stated and
proved in Lean.

The code is a model's, so it runs under bubblewrap: its own mount, network,
process and IPC namespaces; the system libraries and the compute environment
read-only; a private working directory; none of the user's files, keys or
configuration. Memory, tasks and CPU share are capped by a systemd user scope
(a cgroup) when the user's systemd answers, by RLIMIT_DATA otherwise; CPU time
and file size by rlimits; the wall clock by a timeout; and the whole process
tree dies with it.

Not RLIMIT_AS: it counts reserved address space, and on this 384-core machine
a solver that starts a thread per core (HiGHS does) reserves gigabytes of
stacks and malloc arenas it never touches, so it aborted under an 8 GB cap.
"""

from __future__ import annotations

import os
import resource
import shutil
import signal
import subprocess
import tempfile
import time
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

# Read-only system directories the interpreter and its libraries need. On a
# merged-/usr system /bin, /lib and /lib64 are symlinks into /usr.
_SYSTEM = ("/usr", "/etc/alternatives", "/etc/ld.so.cache", "/etc/ld.so.conf",
           "/etc/ld.so.conf.d", "/etc/localtime")
_SYMLINKS = {"/bin": "usr/bin", "/lib": "usr/lib", "/lib64": "usr/lib64", "/sbin": "usr/sbin"}
OUTPUT_LIMIT = 200_000  # bytes of stdout/stderr kept


@dataclass
class RunResult:
    ok: bool
    stdout: str
    stderr: str
    returncode: int
    elapsed: float
    timed_out: bool = False
    error: str = ""  # the sandbox itself could not run

    def report(self, limit: int = 8000) -> str:
        if self.error:
            return f"the sandbox could not run: {self.error}"
        if self.timed_out:
            head = f"timed out after {self.elapsed:.0f}s"
        elif self.returncode in (-9, 137):
            head = f"killed after {self.elapsed:.2f}s (most likely the memory limit)"
        else:
            head = f"exit {self.returncode} in {self.elapsed:.2f}s"
        parts = [head]
        if self.stdout.strip():
            parts.append("stdout:\n" + _clip(self.stdout, limit))
        if self.stderr.strip():
            parts.append("stderr:\n" + _clip(self.stderr, limit // 2))
        return "\n".join(parts)


def _clip(text: str, limit: int) -> str:
    if len(text) <= limit:
        return text.rstrip()
    half = limit // 2
    return f"{text[:half].rstrip()}\n... [{len(text) - limit} characters cut] ...\n{text[-half:].rstrip()}"


def _capture_output(data: bytes) -> str:
    """Keep both ends of a long stream, including its final result."""
    if len(data) <= OUTPUT_LIMIT:
        return data.decode("utf-8", "replace")
    marker = b"\n... [output truncated] ...\n"
    first = (OUTPUT_LIMIT - len(marker)) // 2
    last = OUTPUT_LIMIT - len(marker) - first
    return (data[:first] + marker + data[-last:]).decode("utf-8", "replace")


def unavailable(python: str | os.PathLike | None) -> str:
    """Why the sandbox cannot run here, or '' when it can."""
    if not python:
        return "no compute environment is configured (`compute_python`)"
    if not Path(python).is_file():
        return f"the compute interpreter {python} does not exist"
    if shutil.which("bwrap") is None:
        return "bubblewrap (`bwrap`) is not installed"
    return ""


@dataclass
class Engine:
    """Which interpreter a run uses, and its wall clock."""
    name: str  # one of ENGINES
    python: str
    timeout: float

    @property
    def sage(self) -> bool:
        return self.name == "sage"


ENGINES = ("python", "sage")


def sage_configured(cfg) -> bool:
    """Whether runs may ask for Sage: its environment is configured and there."""
    return isinstance(engine(cfg, "sage"), Engine)


def engine(cfg, name: str = "python", timeout: float = 0) -> Engine | str:
    """The interpreter for `name` under `cfg`, or why there is none.

    A Sage run uses the Sage environment's own interpreter and the longer of
    `compute_sage_timeout` and `compute_timeout` (its import alone takes
    seconds); `timeout`, when given, overrides either.
    """
    name = (name or "python").strip().lower()
    if name == "python":
        why = unavailable(cfg.compute_python)
        return why or Engine("python", cfg.compute_python, timeout or cfg.compute_timeout)
    if name == "sage":
        py = cfg.compute_sage_python
        if not py:
            return "no Sage environment is configured (`compute_sage_python`)"
        why = unavailable(py)
        return why or Engine("sage", py, timeout or max(cfg.compute_sage_timeout,
                                                        cfg.compute_timeout))
    return f"unknown engine {name!r}: one of {', '.join(ENGINES)}"


def _scope_env() -> dict[str, str]:
    """The environment `systemd-run --user` needs; cron does not set it."""
    env = dict(os.environ)
    runtime = f"/run/user/{os.getuid()}"
    if "XDG_RUNTIME_DIR" not in env and os.path.isdir(runtime):
        env["XDG_RUNTIME_DIR"] = runtime
    return env


@lru_cache(maxsize=1)
def _scopes_work() -> bool:
    """Whether a transient systemd user scope can be made here (its cgroup limits memory)."""
    if shutil.which("systemd-run") is None:
        return False
    try:
        return subprocess.run(["systemd-run", "--user", "--scope", "-q", "true"],
                              env=_scope_env(), capture_output=True, timeout=20).returncode == 0
    except (OSError, subprocess.TimeoutExpired):
        return False


def _scope(mem_mb: int, threads: int) -> list[str]:
    return ["systemd-run", "--user", "--scope", "-q", "--collect",
            "-p", f"MemoryMax={mem_mb}M", "-p", "MemorySwapMax=0",
            "-p", "TasksMax=1024", "-p", f"CPUQuota={threads * 100}%", "--"]


def _sage_env(prefix: Path) -> list[str]:
    """What Sage needs to start in the sandbox: writable places of its own, in /tmp.

    Without DOT_SAGE it would write its caches and GAP workspace (60 MB) under
    HOME. Measured in the sandbox (Sage 10.9, conda-forge): the import takes
    1-4 s, a run 3-7 s, 360 MB resident; it starts under a 512 MB cgroup cap,
    and under RLIMIT_DATA (no systemd scope) from 1 GB.
    """
    env = {
        "SAGE_LOCAL": str(prefix),
        "DOT_SAGE": "/tmp/.sage",
        "MPLCONFIGDIR": "/tmp/.sage/matplotlib",
        "XDG_CACHE_HOME": "/tmp/.cache",
        "IPYTHONDIR": "/tmp/.sage/ipython",
    }
    return [a for k, v in env.items() for a in ("--setenv", k, v)]


def _command(python: Path, work: Path, threads: int, sage: bool = False) -> list[str]:
    prefix = python.resolve().parent.parent  # the environment's root
    cmd = ["bwrap", "--unshare-all", "--die-with-parent", "--new-session",
           "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp"]
    for d in _SYSTEM:
        cmd += ["--ro-bind-try", d, d]
    for link, target in _SYMLINKS.items():
        cmd += ["--symlink", target, link]
    cmd += ["--ro-bind", str(prefix), str(prefix),
            "--bind", str(work), "/work", "--chdir", "/work",
            "--clearenv",
            "--setenv", "PATH", f"{prefix}/bin:/usr/bin",
            "--setenv", "HOME", "/work",
            "--setenv", "LANG", "C.UTF-8",
            "--setenv", "PYTHONDONTWRITEBYTECODE", "1",
            "--setenv", "PYTHONUNBUFFERED", "1"]
    for var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
                "NUMEXPR_NUM_THREADS"):
        cmd += ["--setenv", var, str(threads)]
    if sage:
        cmd += _sage_env(prefix)
    return cmd + [str(python), "-I", "/work/main.py"]


def run_python(code: str, *, python: str | os.PathLike, timeout: float = 120,
               mem_mb: int = 8192, threads: int = 4, file_mb: int = 64,
               sage: bool = False) -> RunResult:
    """Run `code` as a script in the sandbox and return what it printed.

    `sage`: `python` is a Sage environment's interpreter, and the run gets the
    writable places and variables Sage starts with (`from sage.all import *`).
    """
    why = unavailable(python)
    if why:
        return RunResult(False, "", "", -1, 0.0, error=why)
    python = Path(python)
    scoped = _scopes_work()

    def limits() -> None:  # in the child, before bwrap starts
        if not scoped:
            mem = mem_mb * 1024 * 1024
            resource.setrlimit(resource.RLIMIT_DATA, (mem, mem))
        cpu = int(timeout * threads) + 5
        resource.setrlimit(resource.RLIMIT_CPU, (cpu, cpu))
        size = file_mb * 1024 * 1024
        resource.setrlimit(resource.RLIMIT_FSIZE, (size, size))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        os.nice(10)

    work = Path(tempfile.mkdtemp(prefix="aftd-compute-"))
    t0 = time.monotonic()
    try:
        (work / "main.py").write_text(code)
        cmd = _command(python, work, threads, sage=sage)
        if scoped:
            cmd = _scope(mem_mb, threads) + cmd
        proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                stdin=subprocess.DEVNULL, preexec_fn=limits,
                                start_new_session=True, env=_scope_env())
        try:
            out, err = proc.communicate(timeout=timeout)
            timed_out = False
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            out, err = proc.communicate()
            timed_out = True
        elapsed = time.monotonic() - t0
        stdout = _capture_output(out)
        stderr = _capture_output(err)
        if proc.returncode != 0 and "bwrap:" in stderr[:200]:
            return RunResult(False, stdout, stderr, proc.returncode, elapsed,
                             error=stderr.strip()[:500])
        return RunResult(proc.returncode == 0 and not timed_out, stdout, stderr,
                         proc.returncode, elapsed, timed_out=timed_out)
    except OSError as e:
        return RunResult(False, "", "", -1, time.monotonic() - t0, error=str(e))
    finally:
        shutil.rmtree(work, ignore_errors=True)
