import AFTD.Prelude
import AFTD.Kb.Tcs.MaxConnectedPerfectCodeRepairCost
import AFTD.Kb.Tcs.PerfectCodeMaxEdgeRepairCost
import AFTD.Kb.Tcs.PerfectCodeEdgeRepairCostExistsOfNeTop
import AFTD.Kb.Tcs.PerfectCodeEdgeRepairCostLeMax
import AFTD.Kb.Tcs.IsPerfectCode
import AFTD.Kb.Tcs.PerfectCodeEdgeRepairCost

/-!
# le_max_connected_perfect_code_repair_cost

Topic: graphs   Node: 5e3ac60f10b8

Provenance: helper lemma. Sanity lemma for the definitions of arXiv:2611.41121 (Maximum Edge Repair Costs of Perfect Codes in Graphs) used to state OP-2848.

If G is a connected graph on Fin n, C is a perfect code of G and the maximum edge repair cost R(G, C) equals the natural number k, then k ≤ M(n) (max_connected_perfect_code_repair_cost n).
-/

theorem le_max_connected_perfect_code_repair_cost (n k : ℕ) (G : SimpleGraph (Fin n)) (C : Set (Fin n))
    (hG : G.Connected) (hC : is_perfect_code G C)
    (hk : perfect_code_max_edge_repair_cost G C = (k : ℕ∞)) :
    k ≤ max_connected_perfect_code_repair_cost n := by
  unfold max_connected_perfect_code_repair_cost
  refine le_csSup ⟨n, ?_⟩ ⟨G, C, hG, hC, hk⟩
  rintro k' ⟨G', C', -, hC', hk'⟩
  have h : perfect_code_max_edge_repair_cost G' C' ≤ ((n : ℕ) : ℕ∞) := by
    unfold perfect_code_max_edge_repair_cost
    refine iSup₂_le ?_
    intro e he
    have hnt : perfect_code_edge_repair_cost G' C' e ≠ ⊤ := by
      intro htop
      have := perfect_code_edge_repair_cost_le_max G' C' e he
      rw [htop, hk'] at this
      exact ENat.natCast_ne_top k' (top_le_iff.mp this)
    obtain ⟨D, -, hDeq⟩ := perfect_code_edge_repair_cost_exists_of_ne_top G' C' e hnt
    rw [hDeq]
    calc (symmDiff C' D).encard ≤ (Set.univ : Set (Fin n)).encard := Set.encard_le_encard (Set.subset_univ _)
      _ = n := by simp [Set.encard_univ]
  rw [hk'] at h
  exact_mod_cast h
