import AFTD.Prelude

/-!
# random_cluster_matrix

Topic: statistical_mechanics   Node: 84affa07dfae

Provenance: formalization of a published result. Source: Fortuin and Kasteleyn, Physica 57 (1972); arXiv:1609.08269

Given a finite simple graph G, edge activities w > 0, and cluster weight q >= 0, the random-cluster connectivity matrix C has entry C_uv equal to the probability that u and v are in the same connected component of a random edge subset A drawn with probability proportional to q^(|A| - |V| + k(A)) prod_{e in A} w_e.
-/

/-- The random-cluster connectivity (two-point susceptibility) matrix C_ij. -/
noncomputable def random_cluster_matrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (q : ℝ) : Matrix V V ℝ := open scoped Classical Matrix BigOperators in
  fun u v =>
    (∑ A ∈ G.edgeFinset.powerset,
      if (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).Reachable u v
      then q ^ ((A.card + Fintype.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent) - Fintype.card V) * ∏ e ∈ A, w e
      else 0) /
    (∑ A ∈ G.edgeFinset.powerset,
      q ^ ((A.card + Fintype.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent) - Fintype.card V) * ∏ e ∈ A, w e)
