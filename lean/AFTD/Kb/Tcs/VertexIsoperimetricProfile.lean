import AFTD.Prelude

/-!
# vertexIsoperimetricProfile

Topic: combinatorics   Node: edf50c4f807c

Provenance: formalization of a published result. Source: arXiv:2612.06458 Sec. 2

For a finite simple graph G, the vertex isoperimetric profile Φ_G(s) is the minimum size of the external boundary |∂X| over all subsets X of V(G) of cardinality s.
-/

/-- The vertex isoperimetric profile of a graph G at cardinality s, giving the minimum external boundary size among all subsets of size s. -/
def vertexIsoperimetricProfile {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) : ℕ :=
  if h : s ≤ Fintype.card V then
    have hne : (Finset.powersetCard s (Finset.univ : Finset V)).Nonempty := by
      rw [Finset.powersetCard_nonempty, Finset.card_univ]
      exact h
    Finset.min' ((Finset.powersetCard s (Finset.univ : Finset V)).image
      (fun X => Finset.card (Finset.filter (fun v => v ∉ X ∧ ∃ u ∈ X, G.Adj u v) Finset.univ))) (hne.image _)
  else 0
