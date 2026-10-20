"""Which proved theorems are research-level results, and why.

The day's News and the weekly report lead with these; everything else Lean
accepted -- the steps a proof was split into, helper lemmas, the small cases a
paper already covers, formalizations of published results -- is listed after
them. Three kinds of result are research-level, each with its own one-line
reason:

1. it settles an entry of the open-problem list: its `statement` link, proved,
   answers the entry; its `negation` link refutes it;
2. it answers a question posed here that grows out of a recent paper (an
   `original` theorem with the `delta` that says what it varies, and an arXiv
   paper in its `source`), or shows a published claim false (an `erratum`);
3. whoever stated or proved it recorded what it adds beyond the literature, in
   the node's `advance` (`aftd add` with `"advance": "..."`): a partial result
   the paper does not have, a research thread's milestone.

A partial result without an `advance` is not research-level by default: most
are the smallest cases, or the paper's own bound, restated. Nor is a question
posed from a textbook, Mathlib or folklore fact (its `source` names no arXiv
paper): those are a known result moved to a neighbouring setting -- the
determinant's identities for the permanent, a classical bound shown sharp by
the obvious example, a definition unfolded -- and a reader in the field
learns nothing from them. One that does go further gets an `advance`.
"""

from __future__ import annotations

import re

from .open_problems import SETTLING_KINDS, OpenProblems
from .store import Node

_ARXIV = re.compile(r"(?<![\d.])\d{4}\.\d{4,5}(?![\d])")


def problem_links(problems: OpenProblems) -> dict[str, tuple[str, str, str]]:
    """Node name -> (entry ref, entry title, link role), for every linked node."""
    out: dict[str, tuple[str, str, str]] = {}
    for p in problems.all():
        for l in p.links:
            name, role = l.get("node", ""), l.get("role", "")
            if out.get(name, ("", "", ""))[2] not in ("statement", "negation"):
                out[name] = (p.ref, p.title, role)
    return out


def research_note(n: Node, links: dict[str, tuple[str, str, str]]) -> str:
    """Why `n` is a research-level result, in one line; "" when it is not."""
    if n.status != "proved" or n.kind not in SETTLING_KINDS:
        return ""
    # Its blog post was dropped: a result not worth a post is not research-level.
    if n.meta.get("not_research"):
        return ""
    # The sentence, without its full stop: callers join several with "; ".
    advance = " ".join(str(n.meta.get("advance") or "").split()).rstrip(".")
    if advance:
        return advance
    ref, title, role = links.get(n.name, ("", "", ""))
    if role == "statement":
        return f"settles {ref} ({title})"
    if role == "negation":
        return f"refutes {ref} ({title})"
    delta = " ".join(str(n.meta.get("delta") or "").split())
    if (n.meta.get("provenance") == "original" and delta
            and _ARXIV.search(str(n.meta.get("source") or ""))):
        return f"a new question answered: {delta}"
    if n.meta.get("provenance") == "erratum":
        source = " ".join(str(n.meta.get("source") or "").split())
        return "shows a published claim false" + (f" ({source})" if source else "")
    return ""


def announced(n: Node, links: dict[str, tuple[str, str, str]]) -> str:
    """`research_note`, once the result's blog post is approved (`blog_approved`,
    agents/blog.py): the News and the weekly report call a result
    research-level only with its post ready, never to take it back later."""
    return research_note(n, links) if n.meta.get("blog_approved") else ""


def candidates(nodes: list[Node], links: dict[str, tuple[str, str, str]]) -> list[Node]:
    """Proved theorems that may be research-level but have no reason recorded:
    partial results on list entries and research threads' theorems."""
    return [n for n in nodes
            if n.status == "proved" and n.kind in SETTLING_KINDS
            and not research_note(n, links)
            and (links.get(n.name, ("", "", ""))[2] == "partial" or n.meta.get("thread"))]
