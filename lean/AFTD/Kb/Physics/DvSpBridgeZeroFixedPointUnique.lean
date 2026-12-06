import AFTD.Prelude
import AFTD.Kb.Physics.DvSpBridgeZeroPowerStrict
import AFTD.Kb.Physics.SpTreeTerminalBridgeCount
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.DvSpConcurrenceEval

/-!
# dv_sp_bridge_zero_fixed_point_unique

Topic: quantum_mechanics   Node: 16eb56a07c65

Provenance: helper lemma.

For every bridge-free binary series-parallel concurrence tree, any interior fixed point is the unique crossing: the evaluation is strictly below the identity on its left and strictly above it on its right.
-/

open Set
namespace DvSingleCrossingWork

theorem rpow_connects (x y : ℝ) (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1)
    (hxy : x < y) : ∃ s : ℝ, 1 < s ∧ y^s = x := by
  have hlogy : Real.log y < 0 := Real.log_neg hy.1 hy.2
  have hlogxy : Real.log x < Real.log y := Real.log_lt_log hx.1 hxy
  let s := Real.log x / Real.log y
  have heq : s * Real.log y = Real.log x := by
    dsimp [s]
    exact div_mul_cancel₀ _ (ne_of_lt hlogy)
  have hs : 1 < s := by
    by_contra h
    have hnonneg := mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (neg_nonneg.mpr hlogy.le)
    nlinarith [heq, hlogxy]
  refine ⟨s, hs, ?_⟩
  rw [Real.rpow_def_of_pos hy.1]
  have heq' : Real.log y * s = Real.log x := by linarith [heq]
  rw [heq', Real.exp_log hx.1]

theorem fixed_point_signs (F : ℝ → ℝ) (r : ℝ) (hr : r ∈ Ioo 0 1) (hfix : F r = r)
    (hrange : ∀ x ∈ Ioo (0:ℝ) 1, F x ∈ Ioc (0:ℝ) 1)
    (hpower : ∀ x ∈ Ioo (0:ℝ) 1, ∀ s : ℝ, 1 < s → F x < 1 → F (x^s) < (F x)^s) :
    (∀ x ∈ Ioo (0:ℝ) r, F x < x) ∧ (∀ x ∈ Ioo r 1, x < F x) := by
  constructor
  · intro x hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1, lt_trans hx.2 hr.2⟩
    obtain ⟨s,hs,heq⟩ := rpow_connects x r hx' hr hx.2
    have hp := hpower r hr s hs (by rw [hfix]; exact hr.2)
    rw [heq,hfix,heq] at hp
    exact hp
  · intro x hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨lt_trans hr.1 hx.1,hx.2⟩
    have hrx := hrange x hx'
    by_cases hu : F x < 1
    · obtain ⟨s,hs,heq⟩ := rpow_connects r x hr hx' hx.1
      have hp := hpower x hx' s hs hu
      rw [heq,hfix] at hp
      by_contra h
      have hle : F x ≤ x := le_of_not_gt h
      have hp_le : (F x)^s ≤ x^s := Real.rpow_le_rpow hrx.1.le hle (by linarith)
      rw [heq] at hp_le
      linarith
    · have heq : F x = 1 := by linarith [hrx.2]
      rw [heq]
      exact hx.2

end DvSingleCrossingWork

theorem dv_sp_bridge_zero_fixed_point_unique (H : SeriesParallelTree) (hb : sp_tree_terminal_bridge_count H = 0) (r : ℝ) (hr : r ∈ Set.Ioo 0 1) (hf : dv_sp_concurrence_eval H r = r) : (∀ x ∈ Set.Ioo (0:ℝ) r, dv_sp_concurrence_eval H x < x) ∧ (∀ x ∈ Set.Ioo r 1, x < dv_sp_concurrence_eval H x) := by
  apply DvSingleCrossingWork.fixed_point_signs (dv_sp_concurrence_eval H) r hr hf
  · exact DvTreeWork.eval_unit H
  · intro x hx s hs hu
    exact dv_sp_bridge_zero_power_strict H hb x s hx hs hu
