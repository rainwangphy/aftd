import AFTD.Prelude
import AFTD.Kb.Physics.DvSpConcurrenceEval
import AFTD.Kb.Physics.DvSpBridgeZeroPowerStrict
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.SpTreeTerminalBridgeCount

/-!
# dv_sp_bridge_count_lt_id

Topic: quantum_mechanics   Node: 0d05445f372d

Provenance: helper lemma. step towards dv_sp_hierarchical_phase_classification

If a tree has at least two terminal bridges, then dv_sp_concurrence_eval H c < c for every c in (0,1).
-/

open Set SeriesParallelTree
namespace DvBridgePowerWork

theorem bridge_power (H : SeriesParallelTree) (c : ℝ) (hc : c ∈ Ioo 0 1) :
    dv_sp_concurrence_eval H c ≤ c^(sp_tree_terminal_bridge_count H) := by
  induction H with
  | leaf => simp [dv_sp_concurrence_eval, sp_tree_terminal_bridge_count]
  | series A B ihA ihB =>
    have hA := DvTreeWork.eval_unit A c hc
    have hB := DvTreeWork.eval_unit B c hc
    change dv_sp_concurrence_eval A c * dv_sp_concurrence_eval B c ≤
      c^(sp_tree_terminal_bridge_count A + sp_tree_terminal_bridge_count B)
    rw [pow_add]
    exact mul_le_mul ihA ihB hB.1.le (pow_nonneg hc.1.le _)
  | parallel A B ihA ihB =>
    change dv_sp_concurrence_eval (.parallel A B) c ≤ c^0
    simpa using (DvTreeWork.eval_unit (.parallel A B) c hc).2

theorem bridge_two_strict (H : SeriesParallelTree) (h : 2 ≤ sp_tree_terminal_bridge_count H)
    (c : ℝ) (hc : c ∈ Ioo 0 1) : dv_sp_concurrence_eval H c < c := by
  have hp := bridge_power H c hc
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  rw [hk, pow_add] at hp
  have hk1 : c^k ≤ 1 := pow_le_one₀ hc.1.le hc.2.le
  have hc2 : c^2 < c := by nlinarith [mul_pos hc.1 (sub_pos.mpr hc.2)]
  have hp2 : c^2 * c^k ≤ c^2 := by
    have ht := mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hk1)
    nlinarith
  linarith

end DvBridgePowerWork

/-- Two or more terminal bridges force dv_sp_concurrence_eval H strictly below id on (0,1). -/
theorem dv_sp_bridge_count_lt_id (H : SeriesParallelTree) (h : 2 ≤ sp_tree_terminal_bridge_count H) :
    ∀ c ∈ Set.Ioo (0:ℝ) 1, dv_sp_concurrence_eval H c < c := by
  intro c hc
  exact DvBridgePowerWork.bridge_two_strict H h c hc
