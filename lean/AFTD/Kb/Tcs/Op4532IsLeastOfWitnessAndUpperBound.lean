import AFTD.Prelude
import AFTD.Kb.Tcs.PlanarReconfigurationStableAt
import AFTD.Kb.Tcs.SimpleGraphIsPlanar
import AFTD.Kb.Tcs.SimpleGraphReconfigurationGraph
import AFTD.Kb.Tcs.GraphMatchingNum

/-!
# op_4532_is_least_of_witness_and_upper_bound

Topic: graphs   Node: 1f3d90b9c71c

Provenance: helper lemma. arXiv:2612.41364 Sec. 6

For any integer Δ ≥ 3, if Δ + 2 is a stability bound for planar graphs of maximum degree at most Δ and there exists a finite simple planar graph G of maximum degree at most Δ such that the extended diameter of R_{Δ+1}(G) is not equal to |V(G)| + μ(G), then Δ + 2 is the least stability bound for that class.
-/

/-- Reduction showing that an upper bound of Δ + 2 and a non-stable witness at Δ + 1 yield the stability threshold Δ + 2. -/
theorem op_4532_is_least_of_witness_and_upper_bound
    (Δ : ℕ) (_hΔ : 3 ≤ Δ)
    (h_up : planar_reconfiguration_stable_at Δ (Δ + 2))
    (h_wit : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      simple_graph_is_planar G ∧ G.maxDegree ≤ Δ ∧
      (simple_graph_reconfiguration_graph G (Δ + 1)).ediam ≠ (Fintype.card V : ℕ∞) + graph_matching_num G) :
    IsLeast {K : ℕ | planar_reconfiguration_stable_at Δ K} (Δ + 2) := by
  constructor
  · exact h_up
  · intro K (hK : planar_reconfiguration_stable_at Δ K)
    rcases h_wit with ⟨V, hf, hd, G, hr, hplanar, hdeg, hne⟩
    by_contra! hlt
    have hle : K ≤ Δ + 1 := by omega
    exact hne (hK V G hplanar hdeg (Δ + 1) hle)
