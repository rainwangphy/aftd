import AFTD.Prelude

/-!
# graph_indep_poly

Topic: combinatorics   Node: 8444003fc12f

Provenance: formalization of a published result. Source: arXiv:2612.26438, Section 1

The independence polynomial I(G; x) of a finite simple graph G is the polynomial in ℝ[X] whose coefficient of degree k is the number of independent sets of cardinality k in G.
-/

/-- The independence polynomial of a finite simple graph in ℝ[X]. -/
noncomputable def graph_indep_poly {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Polynomial ℝ := ∑ k ∈ Finset.range (Fintype.card V + 1), Polynomial.C ((G.indepSetFinset k).card : ℝ) * Polynomial.X ^ k
