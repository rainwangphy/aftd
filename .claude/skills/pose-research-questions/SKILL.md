---
name: pose-research-questions
description: How to find a research question worth formalizing in AFTD -- the patterns researchers follow to find questions, computing small cases before conjecturing, and the kinds of question the Referee vetoes. Use before posing any `original` statement, whether pitching to the Referee or adding one with `aftd add`.
---

# Posing research questions

A good question is one whose answer someone working in the area would want to
know, and which nobody has answered. The Referee vetoes most pitches, and
nearly always for one reason: the question is a textbook theorem, or follows
from one in a line or two. Varying a node of the knowledge base along an axis
produces exactly that, because most of the knowledge base is textbook
material. Good questions come from the research frontier -- what recent papers
prove, conjecture and leave open -- and from computing.

## Where to look

In order of how often they have paid off here:

1. **The open-problem list (OP-n).** Questions papers pose themselves.
2. **The paper-result list (PR-n), and the knowledge base's recent
   `literature` theorems with an arXiv source.** A theorem proved last month
   has a neighbourhood nobody has explored yet. A theorem in a textbook does
   not.
3. **The paper itself** (`paper_search`, `paper_read`): its open-problems
   section, its remarks ("we do not know whether", "it would be interesting",
   "we conjecture", "the condition ... can probably be removed"), the
   hypotheses of its main theorem, and the gap between its lower and upper
   bounds.

4. **Where our own attacks stuck, and what was just settled**
   (`aftd candidates sources`). The campaigns and deep sessions on open
   problems each ended at a named step; and every few days a paper settles a
   problem on the list. Both leave questions nobody has asked yet: see the
   patterns `stalled_step` and `after_breakthrough`.

## The patterns

Name the pattern your question follows in `pattern`.

- **`open_question`**: a question the paper poses. State it exactly as posed,
  then find the part of it you can settle: the smallest open case, one
  direction, or a family of instances.
- **`parameter_gap`**: the paper proves its theorem only for some parameters
  (a divisibility condition, k = 2, n large enough, bipartite graphs). Ask
  about the rest. *Example:* the Droop-Monroe rule was known to satisfy PJR+
  when (k + 1) divides n, and the paper left general n open. That question
  scored highest of any pitched here (significance 4, novelty 4, depth 4), and
  computing small cases found a counterexample at n = 4, k = 2.
- **`small_cases`**: a paper bounds a quantity (an extremal number, a
  threshold, a constant). Compute its exact value for every small parameter,
  compare with the bound, and conjecture the true value from the data.
  *Example:* for the average size of dominating sets containing a vertex, the
  paper's bound is (5n−1)/6. An exhaustive search up to n = 6 gave exactly
  (2n+1)/3 every time, which became a sharper conjecture, and the result that
  (5n−1)/6 is never attained for n ≥ 4 was proved in Lean.
- **`test_conjecture`**: a paper conjectures a formula or an inequality.
  Search small cases for a counterexample before you try to prove it.
  *Example:* a conjectured curvature inequality failed on a 7-vertex graph,
  and the refutation was proved in Lean. Exact computation also showed that a
  conjectured threshold c(n) = ⌈2n/3 − 1⌉ fails at n = 5, where c(5) = 2, for
  a reason that is not degenerate.
- **`hypothesis_necessity`**: for each hypothesis of a recent theorem, is it
  needed? Either give an instance where the conclusion fails without it, or
  prove the theorem without it.
- **`equality_cases`**: a bound is proved. When is it attained? Characterize
  the extremal objects, at least for small sizes.
- **`transfer`**: carry a recent result into a neighbouring setting --
  directed, weighted, hypergraph, another quota or norm, another class of
  instances -- where its proof does **not** go through. Say which step of the
  proof breaks. If none does, the transfer is a corollary, not a question.
- **`bridge`**: connect two recent results from different papers or topics,
  where neither paper does it: one paper's object, another's theorem.
- **`quantitative`**: make an existential or asymptotic result explicit:
  constants, rates, the first n where it holds.

- **`stalled_step`**: an attack on an open problem (ours: a campaign's
  blueprint, a deep session's note) stuck at one step. Make that step the
  question. Read the blueprint's Bottleneck and what was tried, find the
  place where several routes fail for the same reason, and ask for the
  weakest hypothesis under which the step goes through -- or state the
  obstruction exactly and ask whether it is real (a counterexample to the
  step is a result too). The answer must be something the original problem's
  literature would cite, not a lemma private to our route: say which
  published approaches meet the same step. Cite the blueprint and its proved
  lemmas in `kb_basis`.
- **`after_breakthrough`**: a paper has just settled a known problem (or we
  have). Read how: the construction or method works on some range and
  stops. Ask the next question it leaves -- is the new example the smallest,
  does the gap it opens stay bounded or grow, does the method reach the
  neighbouring conjecture it does not mention, what replaces the refuted
  statement. *Model:* after unknotting number was shown non-additive in
  2025 through T(2,7) # mirror T(2,7), the question "does u(T(2,n) # mirror)
  stay bounded as n grows" is exact, new, and wanted by everyone who read
  the paper. Do **not** ask where a refuted statement still holds (the
  special cases that survive are parameter variants); ask about what the
  refutation revealed. Such a question is fresh for weeks, not years: check
  the citing papers before pitching.

## Compute before you conjecture

Every question that turned out well here started from a computation. Before
you pitch:

1. Compute the quantity, or check the claim, on every instance up to the
   largest size that finishes. `compute` runs Python in a sandbox with SymPy,
   NumPy/SciPy, NetworkX, PySAT, Z3, OR-Tools CP-SAT, PARI (cypari2) and nauty's `geng`
   (every graph on n vertices up to isomorphism): use it for searches and
   exact values. With `engine: "sage"` (`aftd compute --sage`) it runs under
   SageMath, slower to start but worth it for exact spectra and characteristic
   polynomials, polynomial rings and Groebner bases, groups (automorphism
   groups, GAP), combinatorial designs, codes, posets and matroids. `experiment` runs Lean's `#eval` on a computable mirror of the
   knowledge base's own definitions, which checks that your Python computes
   the same thing the Lean statement will say.
2. Read the data. Does the published bound look tight? Is there a pattern?
   Is there a counterexample? Most of the time the data changes the question.
3. Pitch the question the data supports, and cite the computations in
   `evidence_ids` (`compute` and `experiment` give each run an id). The
   Referee sees the code and the output.
4. A counterexample or a value found in Python is not yet a result. Write the
   instance down in Lean and check it there (`decide`, or a short proof)
   before you claim anything.

When a question has no small cases to compute (a statement about measures,
say), say why in `no_computation`. The Referee reads that too.

Small cases are evidence, not results. A statement checked for n ≤ 6 is a
conjecture, and the instance n = 3 on its own is not a research question --
unless it settles a case the paper leaves open, or refutes something.

## What gets vetoed

These are the Referee's critiques of questions pitched here, and each one
ended the question:

- **A textbook theorem.** The sphere-packing bound, Kraft's converse, Horn
  clauses closed under intersection, the DPLL splitting rule, the 2-approximation
  for vertex cover. These are worth formalizing as `literature`, with a
  citation. They are not research.
- **An API lemma.** "Follows in three lines from the reconstruction theorem."
  "One application of the existing lemma to the product polynomial."
- **A disguised triviality.** Under the stated formalization the claim reduces
  to "a subset of equal cardinality is the whole set", or to the algebraic
  identity (4 − 2t) + 2(t − 1) = 2.
- **Off by a definition.** A "tightness" instance where the algorithm is in
  fact optimal (ALG/OPT = 1), or an Eulerian walk on a directed tree.
- **Out of reach as stated.** "Does a polynomial-time algorithm exist with
  ratio < 4/3?" needs complexity theory that Mathlib does not have, and nobody
  knows the answer. State a combinatorial core you can attack instead.
- **A degenerate case.** The empty graph, n = 0, a one-vertex instance:
  these answer nothing. Restate on the range where the question means
  something.
- **The wrong axis.** A "stronger result" must imply the baseline. When it
  does not, it is a new setting or a boundary case.

## Before you pitch, check

- Name the closest known result (`baseline`), and say why its proof does not
  already answer your question.
- Name the nearest **weaker** statement (one hypothesis more, a smaller
  range, a worse constant) and say what yours asserts beyond it and why
  that surplus is supported and wanted. If every consequence you care about
  already follows from the weaker one, pitch the weaker one.
- Write the strongest case that the question is uninteresting, and answer
  it in the `rationale`. If you cannot, neither can the Referee.
- Try it first, briefly. A question you settle in twenty minutes was not an
  open problem: add it as a result instead. That you could not settle it is
  not evidence that it is hard.
- Search the knowledge base, memory (`memory_search`: was it tried, refuted,
  vetoed?) and Mathlib.
- Make it precise enough that there is one way to formalize it.
- Write the `rationale` for the Referee: who would want the answer, and what
  the computations showed.
