import AFTD.Prelude

/-!
# hypergraph_weight

Topic: combinatorics   Node: 28547415f341

Provenance: formalization of a published result. Source: arXiv:2612.05804 Section 1

For a hypergraph G on a vertex type V and a vertex weighting w : V → ℝ, the hypergraph weight of G under w is the sum over all edges e in G of the product of w(v) over v in e.
-/

/-- The weight of a hypergraph under a vertex weighting. -/
def hypergraph_weight {V : Type*} (G : Finset (Finset V)) (w : V → ℝ) : ℝ := ∑ e ∈ G, ∏ v ∈ e, w v
