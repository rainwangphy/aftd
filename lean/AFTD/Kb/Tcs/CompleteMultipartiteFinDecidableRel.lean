import AFTD.Prelude
import AFTD.Kb.Tcs.CompleteMultipartiteFin

/-!
# complete_multipartite_fin_decidableRel

Topic: graphs   Node: 9b3e22e0c9d5

Provenance: helper lemma. step towards op_3472_degree_monotone_extremal_eq_distinct_part_turan

Adjacency in the complete multipartite graph K_{a_1,...,a_k} on the sigma type Σ i, Fin (a i) is decidable.
-/

/-- Adjacency of `complete_multipartite_fin a` is decidable (it is a pullback of `⊤` along `Sigma.fst`). -/
instance complete_multipartite_fin_decidableRel (k : ℕ) (a : Fin k → ℕ) : DecidableRel (complete_multipartite_fin a).Adj := by
  unfold complete_multipartite_fin SimpleGraph.completeMultipartiteGraph
  infer_instance
