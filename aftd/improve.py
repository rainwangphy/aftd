"""The improver: AFTD changes its own prover, judged by the bench (the RSI
loop L3; the user, 2026-12-02: "我觉得这个RSI的感觉还不够 ... 其他的你去搞就行").

Until now every change to how the agents work was made by hand, outside
the system. Here the system makes it: once a week (scripts/improve.sh,
`improve_weekday`)

1. the current policy -- the prover's base prompt, state/policy/
   prover_system.md, or PROVER_SYSTEM when none was promoted -- has a dev
   run on the frozen bench (aftd/bench.py; time travel, cold, sealed);
2. a Codex session (scripts/codex_improve.md) reads that run's failures
   and the live prover's failure record and writes one candidate policy,
   a bounded edit aimed at one failure pattern, with its hypothesis;
3. the candidate runs on the same dev items;
4. it is kept only if it wins on the paired items by `improve_min_gain`
   or more, with no more than half as many losses as wins, and then holds
   on the held-out test split (no worse than the current policy there);
5. a kept candidate is promoted: the lanes read it at their next start;
   the policy it replaces is archived; state/improve/log.md says why.

Lean is the judge of every proof the bench counts, and the bench's item
names may not appear in a candidate (a policy that names the test items
would pass by leaking them).
"""

from __future__ import annotations

import difflib
import hashlib
import json
import time
from pathlib import Path

POLICY = "state/policy/prover_system.md"
IMPROVE = "state/improve"


def prover_policy(cfg) -> str:
    from .agents.prompts import PROVER_SYSTEM
    try:
        text = (Path(cfg.root) / POLICY).read_text(encoding="utf-8")
    except OSError:
        return PROVER_SYSTEM
    return text if text.strip() else PROVER_SYSTEM


def phash(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:10]


def _runs_path(cfg) -> Path:
    return Path(cfg.root) / IMPROVE / "runs.json"


def runs(cfg) -> dict:
    try:
        return json.loads(_runs_path(cfg).read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}


def register(cfg, h: str, split: str, tag: str) -> None:
    r = runs(cfg)
    r.setdefault(h, {})[split] = tag
    p = _runs_path(cfg)
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(r, indent=1) + "\n", encoding="utf-8")


def tag_for(cfg, h: str, split: str) -> str:
    """The run of policy `h` on `split`: the registered one, else a new name."""
    return runs(cfg).get(h, {}).get(split) or f"policy-{h}-{split}"


def rows(cfg, tag: str) -> dict[str, dict]:
    from .bench import load_results, run_dir
    return {r["id"]: r for r in load_results(run_dir(cfg, tag))}


def complete(cfg, tag: str) -> bool:
    from .bench import run_dir
    return (run_dir(cfg, tag) / "summary.json").is_file()


def solved(r: dict | None) -> bool:
    return bool(r) and r.get("outcome") == "proved"


def paired(cfg, base: str, cand: str) -> dict:
    a, b = rows(cfg, base), rows(cfg, cand)
    both = sorted(set(a) & set(b))
    wins = [i for i in both if solved(b[i]) and not solved(a[i])]
    losses = [i for i in both if solved(a[i]) and not solved(b[i])]
    return {"n": len(both), "base": sum(solved(a[i]) for i in both),
            "cand": sum(solved(b[i]) for i in both),
            "wins": [b[i]["name"] for i in wins], "losses": [a[i]["name"] for i in losses]}


def verdict(cfg, base: str, cand: str, stage: str) -> tuple[bool, str]:
    """dev: the candidate must win; test: it must not lose ground."""
    p = paired(cfg, base, cand)
    w, l = len(p["wins"]), len(p["losses"])
    head = f"{stage}: {p['cand']} vs {p['base']} of {p['n']} paired items ({w} won, {l} lost)"
    if p["n"] == 0:
        return False, head + ": no paired items"
    if stage == "dev":
        ok = w - l >= cfg.improve_min_gain and l * 2 <= w
        return ok, head + ("" if ok else f": needs a net gain of {cfg.improve_min_gain} "
                                          "and at most half as many losses as wins")
    ok = p["cand"] >= p["base"]
    return ok, head + ("" if ok else ": worse on the held-out items")


def bench_names(cfg) -> set[str]:
    from .bench import suite_path
    try:
        suite = json.loads(suite_path(cfg, cfg.improve_suite).read_text())
    except (OSError, ValueError):
        return set()
    return {it["name"] for it in suite.get("items", []) if it.get("name")}


def check_candidate(cfg, text: str) -> str:
    """Why a candidate policy cannot be benched, or ""."""
    if len(text.strip()) < 2000:
        return "too short to be the prover's whole base prompt"
    base = prover_policy(cfg)
    changed = sum(1 for ln in difflib.unified_diff(base.splitlines(), text.splitlines(), n=0,
                                                   lineterm="")
                  if ln[:1] in "+-" and not ln.startswith(("+++", "---")))
    if changed == 0:
        return "identical to the current policy"
    if changed > cfg.improve_max_lines:
        return (f"{changed} lines changed, more than improve_max_lines "
                f"({cfg.improve_max_lines}): one bounded change at a time")
    leaked = sorted(n for n in bench_names(cfg) if len(n) > 6 and n in text)
    if leaked:
        return "names bench items: " + ", ".join(leaked[:5])
    return ""


def promote(cfg, cand: Path, why: str, now: float | None = None) -> Path:
    now = time.time() if now is None else now
    stamp = time.strftime("%Y%m%d-%H%M", time.localtime(now))
    old = prover_policy(cfg)
    hist = Path(cfg.root) / "state" / "policy" / "history"
    hist.mkdir(parents=True, exist_ok=True)
    (hist / f"{stamp}-{phash(old)}.md").write_text(old, encoding="utf-8")
    dst = Path(cfg.root) / POLICY
    new = cand.read_text(encoding="utf-8")
    tmp = dst.with_suffix(".tmp")
    tmp.write_text(new, encoding="utf-8")
    tmp.replace(dst)
    log(cfg, f"PROMOTED {phash(new)} (was {phash(old)}): {why}", now)
    return dst


def log(cfg, line: str, now: float | None = None) -> None:
    now = time.time() if now is None else now
    p = Path(cfg.root) / IMPROVE / "log.md"
    p.parent.mkdir(parents=True, exist_ok=True)
    with p.open("a", encoding="utf-8") as fh:
        fh.write(f"- {time.strftime('%Y-%m-%d %H:%M', time.localtime(now))} {line}\n")


def due(cfg, done: dict, now: float | None = None) -> str:
    """The week's improve run, as the scheduler's mark ("YYYY-Www"), or ""."""
    if not getattr(cfg, "improve_weekly", False):
        return ""
    t = time.localtime(time.time() if now is None else now)
    week = time.strftime("%G-W%V", t)
    if t.tm_wday != cfg.improve_weekday or t.tm_hour < 1 or done.get("improve") == week:
        return ""
    return week
