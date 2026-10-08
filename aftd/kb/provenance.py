"""Where a result comes from, and how that is said wherever it is published.

Every node records it in `meta["provenance"]`, with the citation in
`meta["source"]`. The three kinds a reader must never confuse:

  literature  a FORMALIZATION: a published result, restated and proved in Lean.
              Credit for the result belongs to the source, which names the
              theorem (paper and theorem number). Lean checks our statement,
              not the paper, so the source also says where the two differ:
              a special case, extra hypotheses, a different proof.
  original    NEW here: not taken from a source. The source cites the related
              work -- the question it answers, earlier partial results -- as
              far as we found any. It may still turn out to be known.
  erratum     a published claim that Lean shows FALSE or incomplete. The source
              names the claim; the statement is the refutation or the repair.

and `lemma`, a step the prover filed towards another result. Definitions use
`literature` (a source defines the concept) or `original`.

Orthogonal to these: whose *Lean* it is. A proof written by someone else and
compiled here carries `meta["lean_from"]` (aftd/kb/lean_import.py): their
repository, commit, files, authors and license, and which declarations are
verbatim, adapted or added here. Such a result is never `original`.
"""

from __future__ import annotations

import re
from pathlib import Path

PROVENANCES = {
    "literature": "formalization of a published result",
    "original": "original, not taken from a source",
    "erratum": "erratum to a published claim",
    "lemma": "helper lemma, filed as a step towards another result",
}
# These cannot stand without a citation: a formalization must say what it
# formalizes, an erratum what it corrects.
NEEDS_SOURCE = ("literature", "erratum")


def check(meta: dict) -> str:
    """Why `meta` does not state its provenance properly, or "" if it does."""
    prov = (meta.get("provenance") or "").strip()
    if not prov:
        return ("no provenance: say whether this is a formalization of a published "
                "result (literature), new here (original), an erratum, or a lemma")
    if prov not in PROVENANCES:
        return f"provenance {prov!r} is not one of {', '.join(PROVENANCES)}"
    if prov in NEEDS_SOURCE and not (meta.get("source") or "").strip():
        what = "what it formalizes" if prov == "literature" else "the claim it corrects"
        return f"provenance {prov!r} needs a source naming {what} (paper and theorem number)"
    if meta.get("lean_from"):
        from .lean_import import check as check_import

        if prov == "original":
            return ("an imported proof is someone else's work, not original here: use "
                    "literature (with the result's source) or lemma")
        return check_import(meta["lean_from"])
    return ""


def _one_line(text: str) -> str:
    return " ".join(text.split()).replace("-/", "- /").replace("/-", "/ -")


def header_line(meta: dict) -> str:
    """One line for the doc block at the top of a node's Lean module."""
    prov = (meta.get("provenance") or "").strip()
    src = _one_line(meta.get("source") or "")
    if prov == "literature":
        out = f"Provenance: formalization of a published result. Source: {src}"
    elif prov == "erratum":
        out = f"Provenance: erratum. Corrects: {src}"
    elif prov == "original":
        out = "Provenance: original." + (f" Related work: {src}" if src else "")
    elif prov == "lemma":
        out = "Provenance: helper lemma." + (f" {src}" if src else "")
    else:
        return ""
    if meta.get("lean_from"):
        from .lean_import import line

        out = out.rstrip(".") + ". " + _one_line(line(meta["lean_from"]))
    return out


_BLOCK = re.compile(r"(/-!\n# [^\n]*\n\nTopic: [^\n]*\n\n)(Provenance: [^\n]*\n\n)?")


def restamp(path: Path, meta: dict) -> bool:
    """Bring the provenance line of an existing node module up to date, without
    touching anything Lean reads. True if the file changed."""
    if not path.is_file():
        return False
    text = path.read_text()
    line = header_line(meta)
    new = _BLOCK.sub(lambda m: m.group(1) + (f"{line}\n\n" if line else ""), text, count=1)
    if new == text:
        return False
    path.write_text(new)
    return True
