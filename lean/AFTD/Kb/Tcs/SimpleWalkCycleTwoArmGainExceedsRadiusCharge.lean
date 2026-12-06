import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkCycleRootedSplicePositionFormula
import AFTD.Kb.Tcs.HittingSpliceCycleDenseHalfRowLower
import AFTD.Kb.Tcs.CycleTwoArmSpliceMarginCoversLargeParameters
import AFTD.Kb.Tcs.HittingSplicePathPairSwitchTangentLower
import AFTD.Kb.Tcs.CycleTwoArmSpliceGirthThreeThroughSixSmallBox
import AFTD.Kb.Tcs.CycleTwoArmSpliceGirthSevenThroughNineSmallBox
import AFTD.Kb.Tcs.SimpleWalkRootedSpliceAsymptoticProfile
import AFTD.Kb.Tcs.HittingSplicePathPairGain
import AFTD.Kb.Tcs.HittingSplicePathPairSwitchPoint
import AFTD.Kb.Tcs.HittingSpliceMixedFiniteLowerBound
import AFTD.Kb.Tcs.C

/-!
# simple_walk_cycle_two_arm_gain_exceeds_radius_charge

Topic: graphs   Node: 9e5fa9c0668d

Provenance: helper lemma. AFTD fixed-order and fixed-girth unicyclic extremum question OP-3056, motivated by arXiv:2611.34295, Section 3. The criterion concerns the sum of the larger directed hit over all vertex pairs.

The exact co-located two-arm cycle splice gain strictly exceeds ab(3g+2b)g/4 for every circumference g≥3 and every 1≤a≤b.
-/

open Finset CycleMargin CycleGain
namespace CycleLower
theorem path (g a b : ℕ) (hab : a≤b) :
    base g a b ≤ 12*hitting_splice_path_pair_gain g (a+b) a ∧
    base g a b+extra g a ≤ 12*hitting_splice_path_pair_gain g (a+b) a := by
  have h₂ := hitting_splice_path_pair_switch_tangent_lower g (a+b) a (by omega)
  have h₀ : 0 ≤ SpliceLine.pairs (a+b) (SpliceTangent.err g (a+b) a) := by
    apply sum_nonneg; intro j hj; apply sum_nonneg; intro i hi
    exact (hitting_splice_path_pair_switch_point g (a+b) a i j (by omega) (mem_range.mp hi).le).1
  rw [←SpliceTangent.total_err g (a+b) a (by omega)] at h₀
  rw [SplicePathLimits.baseline_form] at h₀ h₂
  push_cast at h₀ h₂
  unfold base extra
  constructor <;> linarith only [h₀,h₂]

theorem row (g a b j : ℕ) (hg : 3≤g) (ha : 1≤a) (hab : a≤b) (hj : j<g) (hj' : 0<j) :
    CycleMargin.floor g a b ≤ term g a b j := by
  let q := (j:ℚ)*((g:ℚ)-j)/(g:ℚ)
  have hg' : 0 < (g:ℚ) := by exact_mod_cast (show 0<g by omega)
  have hjq : (j:ℚ)≤g := by exact_mod_cast hj.le
  have hq : 0≤q := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hjq)) hg'.le
  have hq' : q≤(g:ℚ)/4 := by
    apply (div_le_iff₀ hg').2
    nlinarith only [sq_nonneg (2*(j:ℚ)-g)]
  rw [term,if_neg (by omega)]
  change CycleMargin.floor g a b ≤ SpliceLine.mixed g (a+b) a (((a:ℚ)+b)*q)
  unfold CycleMargin.floor
  by_cases h : g≤b
  · rw [if_pos h]; exact hitting_splice_mixed_finite_lower_bound _ _ _ ha hab _ (mul_nonneg (by positivity) hq)
  · rw [if_neg h]; apply hitting_splice_cycle_dense_half_row_lower g a b hab (by omega)
    linarith only [mul_le_mul_of_nonneg_left hq' (by positivity : 0≤(a:ℚ)+b)]
end CycleLower
theorem cycle_two_arm_large_gain (g a b : ℕ) (hg : 3≤g) (ha : 1≤a) (hab : a≤b)
    (h : Good g a b (CycleMargin.floor g a b)) : penalty g a b < model g a b := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show g≠0 by omega)
  let c := CycleMargin.floor (m+1) a b
  have hs := sum_le_sum (s:=range m) (fun j hj => CycleLower.row (m+1) a b (j+1) hg ha hab (by have := mem_range.mp hj; omega) (by omega))
  rw [sum_const,card_range,nsmul_eq_mul] at hs
  unfold model
  rw [sum_range_succ',show term (m+1) a b 0=0 by simp [term],add_zero]
  obtain ⟨hp₀,hp₁⟩ := CycleLower.path (m+1) a b hab
  rcases h with h|h <;> simp only [CycleMargin.gap,Nat.cast_succ,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at h hp₀ hp₁ hs ⊢ <;>
    linarith only [h,hp₀,hp₁,hs]
open CycleGain CycleMargin

theorem simple_walk_cycle_two_arm_gain_exceeds_radius_charge (g a b : ℕ) (hg : 3≤g) (ha : 1≤a) (hab : a≤b) : CycleMargin.penalty g a b < CycleGain.model g a b := by
  rcases cycle_two_arm_splice_margin_covers_large_parameters g a b hg ha hab with h|⟨h₁,h₂⟩
  · exact cycle_two_arm_large_gain g a b hg ha hab h
  · by_cases h : g≤6
    · exact cycle_two_arm_splice_girth_three_through_six_small_box _ _ _ hg h ha hab h₂
    · exact cycle_two_arm_splice_girth_seven_through_nine_small_box _ _ _ (by omega) h₁ ha hab h₂
