"""The REPL and `lake build` elaborate under the same options.

The REPL applies `Config.lean_options`, `max_heartbeats` and `max_rec_depth`
at startup; `lake build` reads `[leanOptions]` from lean/lakefile.toml. When
the two drift the REPL accepts proofs the offline build rejects -- which is
how a node needing a recursion depth above Lean's default of 512 sat in the
knowledge base as proved. Run with `python3 tests/test_lean_options.py`.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from aftd.config import Config


def lakefile_options() -> dict[str, str]:
    text = (ROOT / "lean" / "lakefile.toml").read_text()
    section = text.split("[leanOptions]", 1)[1].split("\n[", 1)[0]
    out = {}
    for line in section.splitlines():
        line = line.split("#", 1)[0].strip()
        m = re.match(r"([\w.]+)\s*=\s*(.+)", line)
        if m:
            out[m.group(1)] = m.group(2).strip().strip('"')
    return out


def main() -> int:
    cfg = Config()
    repl = {
        **{k: str(v).lower() for k, v in cfg.lean_options.items()},
        "maxHeartbeats": str(cfg.max_heartbeats),
        "maxRecDepth": str(cfg.max_rec_depth),
    }
    lake = lakefile_options()
    fails = 0
    for k, v in repl.items():
        ok = lake.get(k) == v
        print(("  PASS  " if ok else "  FAIL  ") + f"{k}: REPL {v}, lakefile {lake.get(k)}")
        fails += not ok
    print(f"\n{'ALL PASSED' if not fails else f'{fails} FAILURE(S)'}")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
