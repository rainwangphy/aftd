import AFTD.Prelude
import AFTD.Tactic.NumBounds

/-!
# coloring_profile_row_scale

Topic: information   Node: e9c1054e0409

Provenance: helper lemma. Whole-row refinement toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

For t ≥ 256, c ≥ 2, and z > 0 satisfying cz < 1 and the integer-core inequalities xz ≤ (1−(c−x)z)^t for all natural x < c, we have t(cz)((c−1)z) ≤ 7/40.
-/

namespace ColoringRows

lemma core_choice (c : ℕ) (hc : 2 ≤ c) :
    ∃ (x : ℕ) (p b : ℝ), x < c ∧ 0 < p ∧ p < 1 ∧ (c : ℝ)*p = x ∧
      0 < b ∧ 1 ≤ (1-p)*b ∧ ((c : ℝ)-1)*b^2 ≤ c*(256*(7/40)) ∧
      ((c : ℝ)-1)*b ≤ c*((7/40)*p*Real.exp ((1-p)*b)) := by
  by_cases h : c < 5
  · interval_cases c
    · refine ⟨1,1/2,9,by decide,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
        by norm_num,?_⟩
      norm_num
      num_ineq
    · refine ⟨1,1/3,8,by decide,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
        by norm_num,?_⟩
      norm_num
      num_ineq
    · refine ⟨1,1/4,15/2,by decide,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
        by norm_num,?_⟩
      norm_num
      num_ineq
  have hc0 : (0 : ℝ) < c := by positivity
  let p := ((c/5 : ℕ) : ℝ) / c
  have heq : (c : ℝ)*p = ((c/5 : ℕ) : ℝ) := mul_div_cancel₀ _ hc0.ne'
  have hl : 1/9 ≤ p := by
    apply (le_div_iff₀ hc0).mpr
    have : (c : ℝ) ≤ 9 * ((c/5 : ℕ) : ℝ) := by exact_mod_cast (show c ≤ 9*(c/5) by omega)
    linarith
  have hr : p ≤ 1/5 := by
    apply (div_le_iff₀ hc0).mpr
    have : 5 * ((c/5 : ℕ) : ℝ) ≤ c := by exact_mod_cast (show 5*(c/5) ≤ c by omega)
    linarith
  refine ⟨c/5,p,20/3,by omega,by linarith,by linarith,heq,by norm_num,by linarith,by linarith,?_⟩
  have he : 287 ≤ Real.exp (17/3) := by num_ineq
  have hmul := mul_le_mul he (Real.add_one_le_exp ((1-p)*(20/3)-17/3))
    (by linarith) (Real.exp_pos _).le
  rw [← Real.exp_add,show 17/3+((1-p)*(20/3)-17/3) = (1-p)*(20/3) by ring] at hmul
  have hx : 20/3 ≤ 7/40*p*Real.exp ((1-p)*(20/3) ) := by
    nlinarith only [mul_le_mul_of_nonneg_left hmul (show 0 ≤ p by linarith),
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr),hr]
  linarith only [mul_le_mul_of_nonneg_left hx hc0.le]

end ColoringRows

theorem coloring_profile_row_scale
    (t c : ℕ) (ht : 256 ≤ t) (hc : 2 ≤ c)
    (z : ℝ) (hz : 0 < z) (hcz : (c : ℝ)*z < 1)
    (h : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1 - ((c : ℝ)-x)*z)^t) :
    (t : ℝ) * (c*z) * (((c : ℝ)-1)*z) ≤ 7/40 := by
  obtain ⟨x,p,b,hx,hp,hp1,he,hb,hbp,hb2,hbexp⟩ := ColoringRows.core_choice c hc
  let a : ℝ := t*(c*z)
  have ha : 0 < a := by unfold a; positivity
  have hc' : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have ht' : (256 : ℝ) ≤ t := by exact_mod_cast ht
  have hgoal : ((c : ℝ)-1)*a^2 ≤ c*(t*(7/40)) := by
    rcases le_total a b with hab|hab
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab 2)
        (by linarith : 0 ≤ (c : ℝ)-1)).trans (hb2.trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht' (by norm_num)) (by positivity)))
    have heq : (1-p)*a = (t : ℝ)*(((c : ℝ)-x)*z) := by
      rw [← he]; unfold a; ring
    have htest : p*a*Real.exp ((1-p)*a) ≤ t := by
      have he' : (1-((c : ℝ)-x)*z)^t ≤ Real.exp (-((1-p)*a)) := by
        rw [heq,← mul_neg,Real.exp_nat_mul]
        apply pow_le_pow_left₀
        · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) x) hz.le]
        linarith only [Real.add_one_le_exp (-(((c : ℝ)-x)*z))]
      rw [Real.exp_neg,inv_eq_one_div] at he'
      have hl := (le_div_iff₀ (Real.exp_pos _)).mp ((h x hx).trans he')
      have hpa : p*a = (t : ℝ)*(x*z) := by rw [← he]; unfold a; ring
      rw [hpa]
      linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) t)]
    have hxexp : a ≤ b * Real.exp ((1-p)*(a-b)) := by
      linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((1-p)*(a-b))) hb.le,
        mul_le_mul_of_nonneg_right hbp (sub_nonneg.mpr hab)]
    have hstep : ((c : ℝ)-1)*a ≤ c*(7/40*p*Real.exp ((1-p)*a)) := by
      have hh := mul_le_mul_of_nonneg_right hbexp (Real.exp_pos ((1-p)*(a-b))).le
      rw [mul_assoc (c : ℝ),mul_assoc (7/40*p),← Real.exp_add,
        show (1-p)*b+(1-p)*(a-b) = (1-p)*a by ring] at hh
      linarith only [hh,mul_le_mul_of_nonneg_left hxexp (by linarith : 0 ≤ (c : ℝ)-1)]
    linarith only [mul_le_mul_of_nonneg_right hstep ha.le,
      mul_le_mul_of_nonneg_left htest (Nat.cast_nonneg (α := ℝ) c)]
  apply le_of_mul_le_mul_left _ (show 0 < (c : ℝ)*t by positivity)
  unfold a at hgoal
  linarith only [hgoal]
