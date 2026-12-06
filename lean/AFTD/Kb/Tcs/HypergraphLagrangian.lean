import AFTD.Prelude

/-!
# hypergraph_lagrangian

Topic: combinatorics   Node: 8d522778004c

Provenance: formalization of a published result. Source: arXiv:2612.05804 Section 1

The Lagrangian of a hypergraph G on a finite vertex type V is the supremum of its weight over all weightings w in the standard probability simplex on V.
-/

/-- The Lagrangian of a hypergraph on a finite vertex type. -/
noncomputable def hypergraph_lagrangian {V : Type*} [Fintype V] (G : Finset (Finset V)) : ℝ := sSup { ∑ e ∈ G, ∏ v ∈ e, w v | w ∈ stdSimplex ℝ V }
