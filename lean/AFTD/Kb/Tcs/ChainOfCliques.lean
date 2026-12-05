import AFTD.Prelude

/-!
# chainOfCliques

Topic: graphs   Node: 24719b34e7b2

Provenance: formalization of a published result. Source: arXiv:2612.04413 Sec. 6.2

The graph P^[r]_k is a chain of k cliques of order r, where consecutive cliques share exactly one cut-vertex and non-consecutive cliques are disjoint and nonadjacent.
-/

/-- The chain P^[r]_k of k cliques of order r sharing consecutive cut-vertices. -/
def chainOfCliques (k : ℕ) (r : ℕ) : SimpleGraph (Fin (1 + k * (r - 1))) := SimpleGraph.fromRel fun u v =>
    ∃ i : Fin k,
      i.val * (r - 1) ≤ u.val ∧ u.val ≤ (i.val + 1) * (r - 1) ∧
      i.val * (r - 1) ≤ v.val ∧ v.val ≤ (i.val + 1) * (r - 1)
