import AFTD.Prelude
import AFTD.Kb.Tcs.MaxConnectedPerfectCodeRepairCost
import AFTD.Kb.Tcs.PerfectCodeMaxEdgeRepairCostLeCardSubOne
import AFTD.Kb.Tcs.IsPerfectCode
import AFTD.Kb.Tcs.PerfectCodeMaxEdgeRepairCost

/-!
# max_connected_perfect_code_repair_cost_le_sub_one

Topic: graphs   Node: 096eeddeacb9

Provenance: formalization of a published result. Source: arXiv:2611.41121 (Maximum Edge Repair Costs of Perfect Codes in Graphs), Proposition 54, the upper bound M(n) ≤ n−1.

For every natural number n ≥ 2, max_connected_perfect_code_repair_cost n ≤ n − 1: the largest finite maximum edge repair cost M(n) of a perfect code in a connected graph of order n is at most n − 1.
-/

theorem max_connected_perfect_code_repair_cost_le_sub_one (n : ℕ) (hn : 2 ≤ n) :
    max_connected_perfect_code_repair_cost n ≤ n - 1 := by
  unfold max_connected_perfect_code_repair_cost
  by_cases hne : {k : ℕ | ∃ (G : SimpleGraph (Fin n)) (C : Set (Fin n)), G.Connected ∧ is_perfect_code G C ∧
    perfect_code_max_edge_repair_cost G C = (k : ℕ∞)}.Nonempty
  · refine csSup_le hne ?_
    rintro k ⟨G, C, -, hC, hk⟩
    have h := perfect_code_max_edge_repair_cost_le_card_sub_one (V := Fin n) (by simpa using hn) G C hC
      (by rw [hk]; exact ENat.natCast_ne_top k)
    rw [hk, Nat.card_fin] at h
    exact_mod_cast h
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp
