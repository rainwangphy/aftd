import AFTD.Prelude
import AFTD.Kb.Tcs.EdgeCut

/-!
# IsMinCutTree

Topic: graphs   Node: 66dc4b9a3b95

Provenance: formalization of a published result. Source: arXiv:2612.45294 Theorem 1.1

A tree T on V is an all-pairs minimum cut tree (cut-equivalent tree) for a weighted graph (G, w) if T is a tree and for every pair of distinct vertices u, v, there is an edge e of T whose fundamental cut in G is a minimum weight cut separating u and v.
-/

open scoped Classical in
/-- A tree on V is an all-pairs minimum cut tree for (G, w) if each pair of vertices has a minimum cut given by a fundamental cut of the tree. -/
def IsMinCutTree {V : Type*} [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (T : SimpleGraph V) : Prop := T.IsTree ∧ ∀ u v : V, u ≠ v →
    ∃ e ∈ T.edgeSet, ∃ X : Set V, e ∈ T.edgeSet ∧ edgeCut T X = {e} ∧
      (u ∈ X ↔ v ∉ X) ∧
      ∀ C' : Set (Sym2 V), (∃ Y : Set V, edgeCut G Y = C' ∧ (u ∈ Y ↔ v ∉ Y)) →
        ∑ e ∈ (edgeCut G X).toFinset, w e ≤ ∑ e ∈ C'.toFinset, w e
