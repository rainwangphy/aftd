"""Which items `aftd add` round-trips: by default every new literature,
original or erratum statement, never someone else's Lean; `--roundtrip` every
item, `--no-roundtrip` none; `aftd import` only on request. No Lean, no API
key needed.

Run with `python3 tests/test_add_roundtrip.py`.
"""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from aftd.cli import _roundtrip_mode, _roundtrips, build_parser  # noqa: E402

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + (f"   {detail}" if detail and not cond else ""))
    FAILS += not cond


def main() -> int:
    parser = build_parser()
    mode = lambda *argv: _roundtrip_mode(parser.parse_args(list(argv)).roundtrip)  # noqa: E731
    check("aftd add: claims by default", mode("add", "s.json") == "claims")
    check("aftd add --roundtrip: all", mode("add", "s.json", "--roundtrip") == "all")
    check("aftd add --no-roundtrip: off", mode("add", "s.json", "--no-roundtrip") == "off")
    check("aftd import: off unless asked", mode("import", "s.json") == "off"
          and mode("import", "s.json", "--roundtrip") == "all")

    for prov in ("literature", "original", "erratum"):
        check(f"a new {prov} statement is checked", _roundtrips("claims", {"provenance": prov}))
    check("a lemma is not, by default", not _roundtrips("claims", {"provenance": "lemma"}))
    check("a lemma is, with --roundtrip", _roundtrips("all", {"provenance": "lemma"}))
    check("nothing is, with --no-roundtrip", not _roundtrips("off", {"provenance": "erratum"}))
    check("imported Lean never is", not _roundtrips(
        "all", {"provenance": "literature", "lean_from": {"repo": "x"}}))

    print(f"\n{'all passed' if not FAILS else f'{FAILS} FAILED'}")
    return 1 if FAILS else 0


def test_main():
    assert main() == 0


if __name__ == "__main__":
    sys.exit(main())
