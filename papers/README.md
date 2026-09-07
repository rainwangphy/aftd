# The literature corpus

What the Proposer reads before it formalizes anything. A statement written from
a model's memory of a field drifts -- the hypotheses soften, the constants
change, the names stop matching any textbook index -- and a knowledge base full
of those is correct and useless, because nobody can map it onto what they
already know. So proposals are anchored to sources, and this is where the
sources live.

The contents are third-party papers, so only this README is tracked in git.

## Layout

One plain-text file per source, anywhere under this directory (`.md`, `.txt` or
`.tex`; subdirectories by domain are the convention). An optional header block
supplies the citation:

```
---
title: The Complexity of Theorem-Proving Procedures
authors: Stephen A. Cook
source: STOC 1971
url: https://doi.org/10.1145/800157.805047
topics: np_completeness, complexity_basics
---

...the text...
```

`topics` should name curriculum topics (`python3 -m aftd papers refs` lists
them); it is what `paper_index --topic` filters on.

## Filling it

```bash
# what the curriculum says a topic should be formalized from
python3 -m aftd papers refs --topic np_completeness
python3 -m aftd papers refs --domain tcs

# pull an arXiv paper (metadata always; full text when arXiv has HTML)
python3 -m aftd papers add 2301.04246 --subdir tcs --topics interactive

# ingest something local -- .pdf needs `pdftotext` (brew install poppler)
python3 -m aftd papers add-file ~/refs/sipser-ch4.pdf \
    --subdir tcs --topics computability \
    --title "Sipser, Introduction to the Theory of Computation, ch. 4"

python3 -m aftd papers list
```

Lecture notes and hand-written summaries work as well as papers, and are often
better: what the Proposer needs is the field's phrasing of a definition and the
exact hypotheses of a theorem, not the proofs.

The Proposer can also `paper_fetch` an arXiv id itself mid-run (turn that off
with `"papers_fetch": false`). An empty corpus is not fatal -- it falls back to
the reference list in its prompt -- but it is much weaker.
