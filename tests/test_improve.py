"""The improver (aftd/improve.py): the policy overlay the prover reads, the
candidate check, the paired verdicts, promotion and the weekly schedule. No
Lean and no API key needed.

Run with `python3 tests/test_improve.py`.
"""

from __future__ import annotations

import json
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd import improve as im  # noqa: E402
from aftd.agents.prompts import PROVER_SYSTEM  # noqa: E402
from aftd.config import Config  # noqa: E402
from aftd.daemon import due_jobs  # noqa: E402

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + (f"   {detail}" if detail and not cond else ""))
    FAILS += not cond


def run(root: Path, tag: str, solved: dict[str, bool]) -> None:
    d = root / "state" / "bench" / tag
    d.mkdir(parents=True, exist_ok=True)
    (d / "results.jsonl").write_text("".join(
        json.dumps({"id": i, "name": f"item_{i}", "outcome": "proved" if ok else "open"}) + "\n"
        for i, ok in solved.items()))


def main() -> int:
    tmp = Path(tempfile.mkdtemp())
    cfg = Config()
    cfg.root = tmp
    (tmp / "tests" / "bench").mkdir(parents=True)
    (tmp / "tests" / "bench" / "prover-v1.json").write_text(json.dumps(
        {"items": [{"name": "secret_bench_item_name", "split": "test"}]}))

    print("1. The policy the prover reads")
    check("none promoted: PROVER_SYSTEM", im.prover_policy(cfg) == PROVER_SYSTEM)
    pol = tmp / im.POLICY
    pol.parent.mkdir(parents=True)
    pol.write_text("  \n")
    check("an empty file: PROVER_SYSTEM", im.prover_policy(cfg) == PROVER_SYSTEM)
    pol.unlink()

    print("2. A candidate")
    lines = PROVER_SYSTEM.splitlines()
    one = "\n".join(lines[:5] + ["Before any tactic, restate the goal in one line."] + lines[5:])
    check("one added line: ok", im.check_candidate(cfg, one) == "", im.check_candidate(cfg, one))
    check("identical: refused", "identical" in im.check_candidate(cfg, PROVER_SYSTEM))
    many = "\n".join(lines[:5] + [f"rule {k}" for k in range(60)] + lines[5:])
    check("60 lines: refused", "more than improve_max_lines" in im.check_candidate(cfg, many))
    leak = one + "\nsecret_bench_item_name is proved by simp."
    check("naming a bench item: refused", "names bench items" in im.check_candidate(cfg, leak))
    check("a stub: refused", "too short" in im.check_candidate(cfg, "Prove things."))

    print("3. Paired verdicts")
    cfg.improve_min_gain = 3
    base = {str(k): k < 5 for k in range(20)}
    run(tmp, "base", base)
    run(tmp, "good", {**base, "10": True, "11": True, "12": True, "13": True, "0": False})
    run(tmp, "meh", {**base, "10": True, "11": True})
    run(tmp, "swap", {**base, "10": True, "11": True, "12": True, "13": True, "14": True,
                      "15": True, "16": True, "0": False, "1": False, "2": False, "3": False})
    ok, why = im.verdict(cfg, "base", "good", "dev")
    check("4 won 1 lost: kept", ok, why)
    check("the line says so", "8 vs 5 of 20 paired items (4 won, 1 lost)" in why, why)
    check("+2: not enough", not im.verdict(cfg, "base", "meh", "dev")[0])
    check("7 won 4 lost: too many losses", not im.verdict(cfg, "base", "swap", "dev")[0])
    check("test: no worse is enough", im.verdict(cfg, "base", "base", "test")[0])
    check("test: worse fails", not im.verdict(cfg, "good", "meh", "test")[0])
    check("no paired items", not im.verdict(cfg, "base", "none", "dev")[0])

    print("4. Promotion and the runs")
    h0 = im.phash(PROVER_SYSTEM)
    check("the current policy's run name", im.tag_for(cfg, h0, "dev") == f"policy-{h0}-dev")
    im.register(cfg, h0, "dev", "baseline-gemini-flash-dev")
    check("a registered run is reused", im.tag_for(cfg, h0, "dev") == "baseline-gemini-flash-dev")
    cand = tmp / "cand.md"
    cand.write_text(one)
    im.promote(cfg, cand, "won")
    check("promoted: the prover reads it", im.prover_policy(cfg) == one)
    hist = list((tmp / "state" / "policy" / "history").glob("*.md"))
    check("the old one archived", len(hist) == 1 and hist[0].read_text() == PROVER_SYSTEM)
    check("logged", "PROMOTED" in (tmp / im.IMPROVE / "log.md").read_text())

    print("5. The weekly schedule")
    wed = time.mktime(time.strptime("2026-12-02 03:00", "%Y-%m-%d %H:%M"))  # a Wednesday
    jobs = lambda t, d=None: [j[0] for j in due_jobs(cfg, {"inbox": "x", **(d or {})}, t)]
    check("off by default", "improve" not in jobs(wed))
    cfg.improve_weekly, cfg.improve_weekday = True, 2
    check("on its weekday after 01:00", "improve" in jobs(wed))
    check("not before 01:00", "improve" not in jobs(wed - 2.5 * 3600))
    check("not another day", "improve" not in jobs(wed + 86400))
    check("once a week", "improve" not in jobs(wed, {"improve": time.strftime("%G-W%V", time.localtime(wed))}))
    return 1 if FAILS else 0


if __name__ == "__main__":
    rc = main()
    print("ALL PASSED" if rc == 0 else f"{FAILS} FAILED")
    sys.exit(rc)
