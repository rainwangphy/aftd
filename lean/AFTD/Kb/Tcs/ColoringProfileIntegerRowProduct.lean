import AFTD.Prelude

/-!
# coloring_profile_integer_row_product

Topic: information   Node: 06dfca629da8

Provenance: helper lemma. Scalar certificate for coloring_profile_shared_budget toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

Let a finite set T index positive loads R(i), each an integer multiple of z>0, with s>0 and s+R(i)≤1. If a>0 and a times the sum of reciprocals of R on T equals |T|, the product of s+R(i) is at least (s+a+s max(0,3z−a−2z²/a))^|T|.
-/

namespace ColoringInteger

noncomputable def gap (z a : ℝ) := max 0 (3*z-a-2*z^2/a)
noncomputable def W (s z a : ℝ) := s+a+s*gap z a

lemma pos {s a : ℝ} (hs : 0 < s) (z : ℝ) (ha : 0 < a) : 0 < W s z a :=
  add_pos_of_pos_of_nonneg (add_pos hs ha) (mul_nonneg hs.le (le_max_left _ _))

lemma point {s a x : ℝ} (hs : 0 < s) (ha : 0 < a) (hx : 0 < x) (hl : s+x ≤ 1) :
    s*(x-a) + (1-s)*(a-a^2/x) ≤ (s+a)*(Real.log (s+x)-Real.log (s+a)) := by
  have hh := Real.log_le_sub_one_of_pos (div_pos (add_pos hs ha) (add_pos hs hx))
  rw [Real.log_div (by positivity) (by positivity)] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show 1-(s+a)/(s+x) ≤
    Real.log (s+x)-Real.log (s+a) by linarith only [hh]) (add_pos hs ha).le)
  apply sub_nonneg.mp
  convert! div_nonneg (mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hl)) (sq_nonneg (x-a)))
    (show 0 ≤ x*(s+x) by positivity) using 1
  field_simp
  ring

lemma atom {x z : ℝ} (hz : 0 < z) (hx : 0 < x) (h : ∃ n : ℕ, x = n*z) :
    3*z-2*z^2/x ≤ x := by
  obtain ⟨n,rfl⟩ := h
  have h1 : ((n : ℝ)*z-z)*((n : ℝ)*z-2*z) ≥ 0 := by
    rcases n with _|(_|n)
    · simp at hx
    · norm_num
    · have hn : (2 : ℝ) ≤ (↑(n+1+1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n+1+1 by omega)
      exact mul_nonneg (by nlinarith) (by nlinarith)
  rw [sub_le_comm,le_div_iff₀ hx]
  nlinarith only [h1]

end ColoringInteger

open Finset in
theorem coloring_profile_integer_row_product {ι : Type} (T : Finset ι) (R : ι → ℝ)
    {s z a : ℝ} (hs : 0 < s) (hz : 0 < z) (ha : 0 < a)
    (hp : ∀ i ∈ T, 0 < R i) (hl : ∀ i ∈ T, s+R i ≤ 1)
    (hi : ∀ i ∈ T, ∃ n : ℕ, R i = n*z) (hm : (∑ i ∈ T, (R i)⁻¹)*a = T.card) :
    (ColoringInteger.W s z a)^T.card ≤ ∏ i ∈ T, (s+R i) := by
  have hp' := ColoringInteger.pos hs z ha
  have hpp : 0 < ∏ i ∈ T, (s+R i) := prod_pos fun i hi => add_pos hs (hp _ hi)
  have hma : (∑ i ∈ T, (R i)⁻¹) = T.card/a := (eq_div_iff ha.ne').mpr hm
  have hgap : (T.card : ℝ)*ColoringInteger.gap z a ≤ (∑ i ∈ T, R i) - T.card*a := by
    unfold ColoringInteger.gap
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg (α := ℝ) _),mul_zero]
    apply max_le
    · have hh (i) (h : i ∈ T) : 2*a ≤ R i + a^2*(R i)⁻¹ := by
        have := hp _ h
        field_simp
        nlinarith [sq_nonneg (a-R i)]
      have hu := sum_le_sum hh
      rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,hma] at hu
      rw [show a^2*((T.card : ℝ)/a) = T.card*a by field_simp] at hu
      exact sub_nonneg.mpr (by nlinarith only [hu])
    · have hh (i) (h : i ∈ T) : 3*z-2*z^2*(R i)⁻¹ ≤ R i := by
        rw [← div_eq_mul_inv]
        exact ColoringInteger.atom hz (hp _ h) (hi _ h)
      have hu := sum_le_sum hh
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,hma] at hu
      field_simp at hu ⊢
      linarith only [hu]
  have hpt (i) (h : i ∈ T) :
      s*(R i-a)+(1-s)*(a-a^2*(R i)⁻¹) ≤ (s+a)*(Real.log (s+R i)-Real.log (s+a)) := by
    rw [← div_eq_mul_inv]
    exact ColoringInteger.point hs ha (hp _ h) (hl _ h)
  have htot := sum_le_sum hpt
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_sub_distrib,sum_sub_distrib,
    sum_sub_distrib,sum_const,sum_const,← mul_sum,hma,nsmul_eq_mul,nsmul_eq_mul,
    show a^2*((T.card : ℝ)/a) = T.card*a by field_simp] at htot
  have hlog := Real.log_le_sub_one_of_pos (div_pos hp' (add_pos hs ha))
  rw [Real.log_div hp'.ne' (by positivity),le_sub_iff_add_le,le_div_iff₀ (by positivity)] at hlog
  rw [← Real.log_le_log_iff (by positivity) hpp,Real.log_pow,
    Real.log_prod (fun i h => (add_pos hs (hp _ h)).ne')]
  apply le_of_mul_le_mul_left _ (add_pos hs ha)
  unfold ColoringInteger.W at hlog ⊢
  linarith only [htot,mul_le_mul_of_nonneg_left hgap hs.le,
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) T.card)]
