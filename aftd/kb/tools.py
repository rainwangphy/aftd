"""The agents' own tool library (the RSI loop L2; the user, 2026-12-02).

A computation an agent writes once and others would write again -- a SAT
encoding of a coloring problem, a search over small graphs, a Hamming-space
enumerator -- is kept as a tool: one Python module in state/tools/<name>.py,
its docstring first (the first line says what it does, the rest how to call
it), and a `_selftest()` that must pass in the sandbox before it is added.

`aftd compute SCRIPT --use a,b` puts the tools' code in front of the script,
in the same sandbox, and records each use in state/tools/usage.jsonl; `aftd
tools list` shows each tool's uses in the last 30 days, so the ones nobody
reaches for are visible and the weekly improver (aftd/improve.py) can retire
them.
"""

from __future__ import annotations

import ast
import json
import os
import re
import time
from pathlib import Path

TOOLS_DIR = "state/tools"
NAME = re.compile(r"^[a-z][a-z0-9_]{2,48}$")


def tools_dir(cfg) -> Path:
    return Path(cfg.root) / TOOLS_DIR


def path(cfg, name: str) -> Path:
    return tools_dir(cfg) / f"{name}.py"


def purpose(source: str) -> str:
    try:
        doc = ast.get_docstring(ast.parse(source)) or ""
    except SyntaxError:
        return ""
    return doc.strip().splitlines()[0] if doc.strip() else ""


def check(source: str) -> str:
    """Why `source` cannot be a tool, or ""."""
    try:
        tree = ast.parse(source)
    except SyntaxError as e:
        return f"syntax error: {e}"
    if not purpose(source):
        return "no docstring: its first line must say what the tool does"
    if not any(isinstance(n, ast.FunctionDef) and n.name == "_selftest" for n in tree.body):
        return "no _selftest(): a function that asserts the tool works on a small case"
    if any(isinstance(n, ast.If) and "__main__" in ast.unparse(n.test) for n in tree.body):
        return "drop the `if __name__ == '__main__'` block: the tool is put in front of scripts"
    return ""


def add(cfg, src: Path, *, name: str = "", by: str = "") -> Path:
    """Add the module at `src` as a tool once its `_selftest()` passes."""
    from ..sandbox import Engine, engine, run_python
    name = name or src.stem
    if not NAME.match(name):
        raise ValueError(f"name {name!r}: lower case, digits and _, 3-49 characters")
    try:
        source = src.read_text(encoding="utf-8")
    except (OSError, UnicodeError) as e:
        raise ValueError(f"cannot read {src}: {e}") from e
    why = check(source)
    if why:
        raise ValueError(why)
    eng = engine(cfg, "python")
    if not isinstance(eng, Engine):
        raise ValueError(f"no sandbox: {eng}")
    res = run_python(source + "\n\n_selftest()\nprint('SELFTEST OK')\n", python=eng.python,
                     mem_mb=cfg.compute_mem_mb, timeout=max(eng.timeout, 120),
                     threads=cfg.compute_threads)
    if not (res.ok and "SELFTEST OK" in res.stdout):
        raise ValueError("_selftest() failed:\n" + res.report(limit=2000))
    dst = path(cfg, name)
    dst.parent.mkdir(parents=True, exist_ok=True)
    if dst.exists():
        old = dst.read_text(encoding="utf-8")
        if old != source:
            (dst.parent / "old").mkdir(exist_ok=True)
            (dst.parent / "old" / f"{name}-{time.strftime('%Y%m%d-%H%M%S')}.py").write_text(
                old, encoding="utf-8")
    dst.write_text(source, encoding="utf-8")
    _log(cfg, {"event": "add", "tool": name, "by": by or os.environ.get("AFTD_SESSION_TAG", "")})
    return dst


def _log(cfg, row: dict) -> None:
    p = tools_dir(cfg) / "usage.jsonl"
    p.parent.mkdir(parents=True, exist_ok=True)
    with p.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps({"ts": round(time.time()), **row}, ensure_ascii=False) + "\n")


def prelude(cfg, names: list[str], *, about: str = "", agent: str = "") -> str:
    """The named tools' code, to go in front of a script; each use recorded.
    Raises ValueError for a name with no tool."""
    parts = []
    for n in names:
        p = path(cfg, n)
        if not p.is_file():
            raise ValueError(f"no tool {n!r} (`aftd tools list`)")
        parts.append(f"# --- tool {n} (state/tools/{n}.py) ---\n" + p.read_text(encoding="utf-8"))
    for n in names:
        _log(cfg, {"event": "use", "tool": n, "about": about, "agent": agent,
                   "session": os.environ.get("AFTD_SESSION_TAG", "")})
    return "\n\n".join(parts) + "\n\n# --- the script ---\n"


def usage(cfg, days: float = 30, now: float | None = None) -> dict[str, dict]:
    now = time.time() if now is None else now
    out: dict[str, dict] = {}
    p = tools_dir(cfg) / "usage.jsonl"
    try:
        lines = p.read_text(encoding="utf-8").splitlines()
    except OSError:
        lines = []
    for ln in lines:
        try:
            r = json.loads(ln)
        except ValueError:
            continue
        u = out.setdefault(r.get("tool", ""), {"uses": 0, "sessions": set(), "added": 0, "last": 0})
        if r.get("event") == "add":
            u["added"] = max(u["added"], r.get("ts", 0))
        elif r.get("event") == "use":
            u["last"] = max(u["last"], r.get("ts", 0))
            if now - r.get("ts", 0) <= days * 86400:
                u["uses"] += 1
                if r.get("session"):
                    u["sessions"].add(r["session"])
    return out


def listing(cfg) -> str:
    d = tools_dir(cfg)
    files = sorted(d.glob("*.py")) if d.is_dir() else []
    if not files:
        return ("No tools yet. A computation others would write again goes in with "
                "`aftd tools add --file MOD.py` (docstring first, a _selftest()).")
    u = usage(cfg)
    rows = []
    for f in files:
        x = u.get(f.stem, {"uses": 0, "sessions": set()})
        rows.append(f"{f.stem:<32} {x['uses']:>4} use(s) in {len(x['sessions'])} session(s), 30 d"
                    f"  {purpose(f.read_text(encoding='utf-8'))}")
    return ("Tools (`aftd tools show NAME`; use: `aftd compute SCRIPT --use NAME[,NAME]`):\n"
            + "\n".join(rows))
