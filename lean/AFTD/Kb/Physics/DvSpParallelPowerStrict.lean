import AFTD.Prelude
import AFTD.Kb.Physics.DvSpParallel
import AFTD.Kb.Physics.DvSpSchmidtLossScaledAddStrict
import AFTD.Kb.Physics.DvSpParallelSchmidtLossAdd
import AFTD.Kb.Physics.DvSpParallelMonotoneInputs
import AFTD.Kb.Physics.DvSpLargeSchmidt
import AFTD.Kb.Physics.DvSpSchmidtLossPowerRatioStrict

/-!
# dv_sp_parallel_power_strict

Topic: quantum_mechanics   Node: ab343b270660

Provenance: helper lemma.

At any unsaturated binary parallel node with two interior concurrence inputs, raising both inputs to the same real power s>1 strictly reduces its output below the s-th power of the original output.
-/

namespace DvSpParallelPowerWork

open Set DvSpSchmidtLossWork

theorem dvTmp_loss_of_concurrence (a : ℝ) (ha : 0 < a) :
    dvTmpF (-Real.log a) = -Real.log (dv_sp_large_schmidt a) := by
  have heq : Real.exp (-2 * -Real.log a) = a^2 := by
    have hid : -2 * -Real.log a = Real.log a + Real.log a := by ring
    rw [hid, Real.exp_add, Real.exp_log ha]
    ring
  dsimp [dvTmpF, dvTmpZ, dv_sp_large_schmidt]
  rw [heq]

theorem dvTmp_schmidt_bounds (a : ℝ) (ha : a ∈ Ioo 0 1) :
    0 < dv_sp_large_schmidt a ∧ dv_sp_large_schmidt a < 1 := by
  have h0 : 0 ≤ 1-a^2 := by nlinarith [ha.1,ha.2]
  have h1 : 1-a^2 < 1 := by nlinarith [ha.1]
  have hsqrt : Real.sqrt (1-a^2) < 1 := by
    calc
      Real.sqrt (1-a^2) < Real.sqrt 1 := Real.sqrt_lt_sqrt h0 h1
      _ = 1 := Real.sqrt_one
  have hsqrt0 := Real.sqrt_nonneg (1-a^2)
  dsimp [dv_sp_large_schmidt]
  constructor <;> linarith

theorem dvTmp_parallel_pos (a b : ℝ) (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) :
    0 < dv_sp_parallel a b := by
  obtain ⟨ha0,ha1⟩ := dvTmp_schmidt_bounds a ha
  obtain ⟨hb0,hb1⟩ := dvTmp_schmidt_bounds b hb
  have hp0 : 0 < max (1/2 : ℝ) (dv_sp_large_schmidt a * dv_sp_large_schmidt b) :=
    lt_of_lt_of_le (by norm_num) (le_max_left ..)
  have hprod : dv_sp_large_schmidt a * dv_sp_large_schmidt b < 1 := by
    have h := mul_pos ha0 (sub_pos.mpr hb1)
    nlinarith
  have hp1 : max (1/2 : ℝ) (dv_sp_large_schmidt a * dv_sp_large_schmidt b) < 1 :=
    max_lt (by norm_num) hprod
  change 0 < 2 * Real.sqrt (max (1/2 : ℝ) (dv_sp_large_schmidt a * dv_sp_large_schmidt b) *
    (1 - max (1/2 : ℝ) (dv_sp_large_schmidt a * dv_sp_large_schmidt b)))
  exact mul_pos (by norm_num) (Real.sqrt_pos.2 (mul_pos hp0 (sub_pos.mpr hp1)))

theorem dvTmp_rpow_log_loss (a s : ℝ) (ha : 0 < a) :
    -Real.log (a ^ s) = s * (-Real.log a) := by
  rw [Real.log_rpow ha]
  ring

theorem dvTmp_parallel_power_strict (a b s : ℝ) (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1)
    (hs : 1 < s) (hu : dv_sp_parallel a b < 1) :
    dv_sp_parallel (a ^ s) (b ^ s) < (dv_sp_parallel a b) ^ s := by
  have hs0 : 0 < s := by linarith
  have ha' : a^s ∈ Ioo (0:ℝ) 1 := ⟨Real.rpow_pos_of_pos ha.1 s, Real.rpow_lt_one ha.1.le ha.2 hs0⟩
  have hb' : b^s ∈ Ioo (0:ℝ) 1 := ⟨Real.rpow_pos_of_pos hb.1 s, Real.rpow_lt_one hb.1.le hb.2 hs0⟩
  have hp : dv_sp_parallel a b ∈ Ioo (0:ℝ) 1 := ⟨dvTmp_parallel_pos a b ha hb, hu⟩
  have ha_le : a^s ≤ a := Real.rpow_le_self_of_le_one ha.1.le ha.2.le hs.le
  have hb_le : b^s ≤ b := Real.rpow_le_self_of_le_one hb.1.le hb.2.le hs.le
  have hmono := dv_sp_parallel_monotone_inputs (a^s) (b^s) a b ⟨ha'.1.le,ha'.2.le⟩ ⟨hb'.1.le,hb'.2.le⟩ ⟨ha.1.le,ha.2.le⟩ ⟨hb.1.le,hb.2.le⟩ ha_le hb_le
  have hq : dv_sp_parallel (a^s) (b^s) ∈ Ioo (0:ℝ) 1 := ⟨dvTmp_parallel_pos _ _ ha' hb', lt_of_le_of_lt hmono hu⟩
  have hxa : 0 < -Real.log a := by linarith [Real.log_neg ha.1 ha.2]
  have hxb : 0 < -Real.log b := by linarith [Real.log_neg hb.1 hb.2]
  have hxp : 0 < -Real.log (dv_sp_parallel a b) := by linarith [Real.log_neg hp.1 hp.2]
  have hxq : 0 < -Real.log (dv_sp_parallel (a^s) (b^s)) := by linarith [Real.log_neg hq.1 hq.2]
  have hadd : dvTmpF (-Real.log (dv_sp_parallel a b)) = dvTmpF (-Real.log a) + dvTmpF (-Real.log b) := by
    rw [dvTmp_loss_of_concurrence _ hp.1, dvTmp_loss_of_concurrence _ ha.1, dvTmp_loss_of_concurrence _ hb.1]
    exact dv_sp_parallel_schmidt_loss_add a b ha hb hu
  have hadd' : dvTmpF (-Real.log (dv_sp_parallel (a^s) (b^s))) =
      dvTmpF (-Real.log (a^s)) + dvTmpF (-Real.log (b^s)) := by
    rw [dvTmp_loss_of_concurrence _ hq.1, dvTmp_loss_of_concurrence _ ha'.1, dvTmp_loss_of_concurrence _ hb'.1]
    exact dv_sp_parallel_schmidt_loss_add (a^s) (b^s) ha' hb' hq.2
  rw [dvTmp_rpow_log_loss _ _ ha.1, dvTmp_rpow_log_loss _ _ hb.1] at hadd'
  have hscaled := dvTmp_scaled_add s (-Real.log a) (-Real.log b) (-Real.log (dv_sp_parallel a b)) hs hxa hxb hxp hadd
  rw [←hadd'] at hscaled
  have hlogloss : s*(-Real.log (dv_sp_parallel a b)) < -Real.log (dv_sp_parallel (a^s) (b^s)) := by
    by_contra h
    have hanti := dvTmpF_strictAnti.antitoneOn hxq (mul_pos hs0 hxp) (le_of_not_gt h)
    linarith
  have hlog : Real.log (dv_sp_parallel (a^s) (b^s)) < Real.log ((dv_sp_parallel a b)^s) := by
    rw [Real.log_rpow hp.1]
    linarith
  have hexp := Real.exp_lt_exp.mpr hlog
  simpa only [Real.exp_log hq.1, Real.exp_log (Real.rpow_pos_of_pos hp.1 s)] using hexp
end DvSpParallelPowerWork

theorem dv_sp_parallel_power_strict (a b s : ℝ) (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (hs : 1 < s) (hu : dv_sp_parallel a b < 1) : dv_sp_parallel (a ^ s) (b ^ s) < (dv_sp_parallel a b) ^ s := by
  exact DvSpParallelPowerWork.dvTmp_parallel_power_strict a b s ha hb hs hu
