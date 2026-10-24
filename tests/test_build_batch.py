"""The offline gate's batched build (LeanEnv.lake_build_batched): requests
waiting for the build lock are built in one `lake build`, each gets its own
verdict, and a failed batch is built again module by module. `lake` itself is
stubbed: no Lean needed.

Run with `python3 tests/test_build_batch.py`.
"""

from __future__ import annotations

import sys
import tempfile
import threading
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import Config  # noqa: E402
from aftd.lean.env import LeanEnv  # noqa: E402

FAILS = 0


def check(what: str, ok: bool) -> None:
    global FAILS
    print(("  ok    " if ok else "  FAIL  ") + what)
    FAILS += not ok


def fake_env(root: Path, bad: set[str]) -> tuple[LeanEnv, list]:
    env = LeanEnv.__new__(LeanEnv)
    env.root, env.cfg, env._build_lock = root, Config(), threading.Lock()
    calls: list = []

    def lake(targets, timeout):
        calls.append(list(targets))
        time.sleep(0.5)
        failed = [t for t in targets if t in bad]
        return (not failed, "error: " + " ".join(failed) if failed else "Build completed")
    env._lake = lake
    return env, calls


def run(env: LeanEnv, targets: list[str]) -> dict:
    out: dict = {}

    def one(t: str, delay: float) -> None:
        time.sleep(delay)
        out[t] = env.lake_build_batched(t)
    threads = [threading.Thread(target=one, args=(t, 0.05 * i)) for i, t in enumerate(targets)]
    for th in threads:
        th.start()
    for th in threads:
        th.join()
    return out


def main() -> int:
    with tempfile.TemporaryDirectory() as d:
        env, calls = fake_env(Path(d), bad=set())
        out = run(env, ["A", "B", "C", "D"])
        check("all four built", all(out[t][0] for t in "ABCD"))
        check(f"in fewer builds than requests ({len(calls)})", len(calls) < 4)
        check("each module once", sorted(t for c in calls for t in c) == list("ABCD"))
        check("queue left empty", not list((Path(d) / ".lake" / "aftd-build-queue").iterdir()))

        env, calls = fake_env(Path(d), bad={"B"})
        out = run(env, ["A", "B", "C"])
        check("the failing module fails", out["B"] == (False, "error: B"))
        check("the others pass", out["A"][0] and out["C"][0])

        env, calls = fake_env(Path(d), bad=set())
        q = Path(d) / ".lake" / "aftd-build-queue"
        (q / "999999999-1-dead.want").write_text('{"target": "Z", "timeout": null}')
        out = run(env, ["A"])
        check("a dead process's request is dropped, not built",
              out["A"][0] and all("Z" not in c for c in calls) and not list(q.iterdir()))

    print("\nALL PASSED" if not FAILS else f"\n{FAILS} FAILURE(S)")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
