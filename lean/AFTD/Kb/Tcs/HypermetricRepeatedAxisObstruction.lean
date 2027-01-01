import AFTD.Prelude

/-!
# hypermetric_repeated_axis_obstruction

Topic: combinatorics   Node: 73592f98f1a7

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

There exist 0<b<t<1 with 2t+13b=6 and 2t/(1−t/2)+13b/(1−b/2)=26/3, for which 2t²+13b²−3 lies in [0,1), 2(1−t²)<1 and (13/12)(1−b²)<1.
-/

theorem hypermetric_repeated_axis_obstruction :
    ∃ t b : ℝ, 0 < b ∧ b < t ∧ t < 1 ∧
      2*t + 13*b = 6 ∧
      2*t/(1-t/2) + 13*b/(1-b/2) = 26/3 ∧
      0 ≤ 2*t^2 + 13*b^2 - 3 ∧
      2*t^2 + 13*b^2 - 3 < 1 ∧
      2*(1-t^2) < 1 ∧ 13/12*(1-b^2) < 1 := by
  let t := (31 + Real.sqrt 6993)/116
  let b := (6-2*t)/13
  have d := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6993)
  have rt : 83 < Real.sqrt 6993 ∧ Real.sqrt 6993 < 84 := by
    constructor <;> nlinarith [Real.sqrt_nonneg 6993]
  have ht : 98/100 < t ∧ t < 1 := by unfold t; constructor <;> linarith
  have hb : 4/13 < b ∧ b < 32/100 := by unfold b; constructor <;> linarith
  have hq : 58*t^2 - 31*t - 26 = 0 := by unfold t; linarith only [d]
  have eq : 2*t/(1-t/2) + 13*b/(1-b/2) = 26/3 := by
    have t0 : 0 < 1-t/2 := by linarith
    have b0 : 0 < 1-b/2 := by linarith
    rw [div_add_div _ _ t0.ne' b0.ne']
    rw [div_eq_div_iff (mul_pos t0 b0).ne' (by norm_num : (3:ℝ) ≠ 0)]
    unfold b
    linarith only [hq]
  have h1 : 2*t+13*b=6 := by unfold b; ring
  exact ⟨t,b,by linarith,by linarith,ht.2,h1,eq,by nlinarith,by nlinarith,by nlinarith,
    by nlinarith⟩
