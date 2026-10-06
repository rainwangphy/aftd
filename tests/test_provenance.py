"""Where a result comes from: the labels, the Lean header, the site and News.
No Lean and no API key needed."""

from __future__ import annotations

import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "platform" / "web"))
sys.path.insert(0, str(ROOT / "platform" / "tests"))

from aftd.kb import provenance  # noqa: E402
from build import build  # noqa: E402
from test_web import decl, kb  # noqa: E402

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label
          + (f"   {detail}" if detail and not cond else ""))
    if not cond:
        FAILS += 1


def main() -> int:
    print("labels")
    ok = provenance.check
    check("a formalization with its source is accepted",
          ok({"provenance": "literature", "source": "arXiv:2601.00001, Theorem 3"}) == "")
    check("a formalization must say what it formalizes",
          "formalizes" in ok({"provenance": "literature"}))
    check("an erratum must name the claim", "corrects" in ok({"provenance": "erratum"}))
    check("an original result may stand without a source", ok({"provenance": "original"}) == "")
    check("no provenance is refused", ok({}) != "")
    check("free text is not a provenance",
          ok({"provenance": "original (kernel computation)"}) != "")

    print("lean header")
    src = {"provenance": "literature", "source": "arXiv:2601.00001, Thm 3 -/ oops"}
    line = provenance.header_line(src)
    check("a formalization says so in its module",
          line.startswith("Provenance: formalization of a published result"))
    check("a source cannot close the doc comment", "-/" not in line)
    text = ("import AFTD.Prelude\n\n/-!\n# foo\n\nTopic: t   Node: abc\n\n"
            "Foo holds.\n-/\n\ntheorem foo : True := trivial\n")
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp) / "Foo.lean"
        p.write_text(text)
        check("restamping adds the line", provenance.restamp(p, {"provenance": "original"}))
        once = p.read_text()
        check("... after the topic line, the Lean untouched",
              "Node: abc\n\nProvenance: original.\n\nFoo holds." in once
              and once.endswith("theorem foo : True := trivial\n"))
        provenance.restamp(p, src)
        check("restamping replaces the line rather than adding another",
              p.read_text().count("Provenance:") == 1 and "formalization" in p.read_text())
        check("restamping again changes nothing", not provenance.restamp(p, src))

    print("site")
    cite = "Some Paper, arXiv:2601.00001, Theorem 3"
    data = kb([decl("known_bound", provenance="literature", citation=cite),
               decl("new_bound", provenance="original", citation="answers arXiv:2601.00001, Q1")],
              [])
    cfg = {"repo": "o/r", "branch": "master", "base_url": "https://o.github.io/r/"}

    def site(news: list[dict]) -> tuple[str, Path]:
        tmp = tempfile.mkdtemp()
        try:
            build(data, [], cfg, Path(tmp) / "_site", news)
        except ValueError as ex:
            return str(ex), Path(tmp) / "_site"
        return "", Path(tmp) / "_site"

    err, out = site([])
    page = (out / "d" / "known_bound" / "index.html").read_text()
    check("a formalization carries its badge", ">formalization</span>" in page)
    check("... and names what it formalizes", "<dt>Formalizes</dt>" in page)
    page = (out / "d" / "new_bound" / "index.html").read_text()
    check("an original result cites its related work", "<dt>Related work</dt>" in page)
    check("the knowledgebase explains the labels",
          'class="small prov-key"' in (out / "knowledgebase" / "index.html").read_text())

    entry = {"date": "2026-10-06", "kind": "proof", "title": "A bound",
             "body": "We prove the bound.", "declarations": ["known_bound"]}
    check("a News entry may not announce only a formalization as a proof",
          "formalization" in site([entry])[0])
    check("... unless it says it formalizes",
          site([{**entry, "body": "A formalization of Theorem 3."}])[0] == "")
    check("a mixed entry is left to the result pages",
          site([{**entry, "declarations": ["known_bound", "new_bound"]}])[0] == "")

    print(f"\n{'ALL PASSED' if not FAILS else str(FAILS) + ' FAILED'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
