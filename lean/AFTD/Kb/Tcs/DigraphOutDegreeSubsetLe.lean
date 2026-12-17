import AFTD.Prelude

/-!
# digraph_out_degree_subset_le

Topic: graphs   Node: 468433265278

Provenance: helper lemma. arXiv:2612.24977 (proof of Lemma 3)

In a directed graph, the number of out-neighbors of a vertex v in a subset A is at most the number of out-neighbors of v in B whenever A is a subset of B.
-/

/-- Monotonicity of out-degree with respect to subset inclusion. -/
lemma digraph_out_degree_subset_le
    {V : Type*} [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    {A B : Finset V} (hAB : A ⊆ B) (v : V) :
    (A.filter (D.Adj v)).card ≤ (B.filter (D.Adj v)).card := by
  exact Finset.card_le_card (Finset.filter_subset_filter (D.Adj v) hAB)
