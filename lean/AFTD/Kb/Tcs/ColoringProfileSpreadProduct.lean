import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileIntegerRowProduct

/-!
# coloring_profile_spread_product

Topic: information   Node: dd032ac9e40d

Provenance: helper lemma. Scalar certificates and sparse residual rows toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

Let nonempty T⊆F have b rows out of t. A real load R is bounded above by v throughout F and positive on T, where s+R≤1, s>0. Let a be the positive harmonic mean on T and M the sum over F. The product of s+R over T is at least (s+a+s max(0,(M−(t−b)v)/b−a))^b.
-/

namespace ColoringSpread

noncomputable def W (s a : ℝ) (t b : ℕ) (M v : ℝ) :=
  s+a+s*max 0 ((M-((t : ℝ)-b)*v)/b-a)

lemma pos {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (t b : ℕ) (M v : ℝ) :
    0 < W s a t b M v :=
  add_pos_of_pos_of_nonneg (add_pos hs ha) (mul_nonneg hs.le (le_max_left _ _))

end ColoringSpread

open Finset in
theorem coloring_profile_spread_product {ι : Type} [DecidableEq ι] {F T : Finset ι}
    (hT : T ⊆ F) (hne : T.Nonempty) (R : ι → ℝ)
    {s a v : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hp : ∀ i ∈ T, 0 < R i) (hl : ∀ i ∈ T, s+R i ≤ 1)
    (hc : ∀ i ∈ F, R i ≤ v) (hm : (∑ i ∈ T, (R i)⁻¹)*a = T.card) :
    (ColoringSpread.W s a F.card T.card (∑ i ∈ F, R i) v)^T.card ≤ ∏ i ∈ T, (s+R i) := by
  have hp' := ColoringSpread.pos hs ha F.card T.card (∑ i ∈ F, R i) v
  have hpp : 0 < ∏ i ∈ T, (s+R i) := prod_pos fun i hi => add_pos hs (hp _ hi)
  have hma : (∑ i ∈ T, (R i)⁻¹) = T.card/a := (eq_div_iff ha.ne').mpr hm
  have hgap : (T.card : ℝ)*max 0 (((∑ i ∈ F, R i)-((F.card : ℝ)-T.card)*v)/T.card-a) ≤ (∑ i ∈ T, R i) - T.card*a := by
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
    · have hn : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr hne
      have hv := sum_le_sum (s := F \ T) (g := fun _ => v) (fun i hi => hc i (mem_sdiff.mp hi).1)
      rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hT,Nat.cast_sub (card_le_card hT)] at hv
      rw [mul_sub,mul_div_cancel₀ _ hn.ne']
      linarith only [hv, sum_sdiff hT (f := R)]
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
  unfold ColoringSpread.W at hlog ⊢
  linarith only [htot,mul_le_mul_of_nonneg_left hgap hs.le,
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) T.card)]
