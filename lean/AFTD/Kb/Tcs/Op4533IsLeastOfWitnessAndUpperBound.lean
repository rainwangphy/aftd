import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteReconfigurationStableAt
import AFTD.Kb.Tcs.SimpleGraphReconfigurationGraph
import AFTD.Kb.Tcs.GraphMatchingNum

/-!
# op_4533_is_least_of_witness_and_upper_bound

Topic: graphs   Node: c01e7f0fbb42

Provenance: helper lemma. arXiv:2612.41364, after Theorem 1

For any integer Δ ≥ 1, if 2Δ - 1 is a stability bound for bipartite graphs of maximum degree at most Δ and there exists a finite simple bipartite graph G of maximum degree at most Δ such that the extended diameter of R_{2Δ-2}(G) is not equal to |V(G)| + μ(G), then 2Δ - 1 is the least stability bound for that class.
-/

/-- Reduction of the stability threshold 2Δ - 1: given the upper bound at 2Δ - 1, if there exists a bipartite graph of maximum degree at most Δ whose reconfiguration graph at 2Δ - 2 does not have extended diameter |V| + μ, then 2Δ - 1 is the least stability bound. -/
theorem op_4533_is_least_of_witness_and_upper_bound
    (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (h_up : bipartite_reconfiguration_stable_at Δ (2 * Δ - 1))
    (h_wit : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.IsBipartite ∧ G.maxDegree ≤ Δ ∧
      (simple_graph_reconfiguration_graph G (2 * Δ - 2)).ediam ≠ (Fintype.card V : ℕ∞) + graph_matching_num G) :
    IsLeast {K : ℕ | bipartite_reconfiguration_stable_at Δ K} (2 * Δ - 1) := by
  constructor
  · exact h_up
  · intro K hK
    rcases h_wit with ⟨V, hf, hd, G, hr, hG, hdeg, hne⟩
    by_contra! hlt
    have hle : K ≤ 2 * Δ - 2 := by omega
    exact hne (hK V G hG hdeg (2 * Δ - 2) hle)
