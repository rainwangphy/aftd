import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileLongScalar

/-!
# coloring_profile_row_reserve

Topic: information   Node: f68f782009d3

Provenance: helper lemma. Scalar certificates and sparse residual rows toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

Suppose t≥4, 2≤b<t, 0<x<q≤1, h≤(q−x)^t, h+x≤q^t. If 2tx≤1 or t(1−q+x)≤1, then tx/(1−h/q^t)<b q^b.
-/

namespace ColoringReserve

lemma quadratic (t : ℕ) {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1) :
    (1-v)^t ≤ 1-t*v+(t : ℝ)*(t-1 : ℝ)*v^2/2 := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have hn : 0 ≤ (n : ℝ)*((n : ℝ)-1) := by
      rcases n with _|n
      · simp
      exact mul_nonneg (Nat.cast_nonneg _) (by simp)
    linarith only [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu),
      mul_nonneg hn (pow_nonneg hv 3)]

lemma threshold (t : ℕ) (ht : 6 ≤ t) :
    (t : ℝ)*(3/4 : ℝ)^(t-2) < 2 := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [show n+1-2 = n-2+1 by omega,pow_succ,Nat.cast_succ]
    have h : (6 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [ih,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (3/4 : ℝ)^(n-2)),
      show 0 < (3/4 : ℝ)^(n-2) by positivity]

lemma two (t : ℕ) (ht : 4 ≤ t) {q x : ℝ} (hq : 0 < q) (hx : 0 < x)
    (hx' : 2*(t : ℝ)*x ≤ 1) :
    (t : ℝ)*q^(t-2) < 2 ∨ 1 < 2*(q-((t : ℝ)-1)*x/2) := by
  by_cases h : 1 < 2*(q-((t : ℝ)-1)*x/2)
  · exact Or.inr h
  left
  have he : q < 3/4 := by linarith only [hx',hx,h]
  by_cases hn : 6 ≤ t
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le he.le _) (Nat.cast_nonneg _)).trans_lt
      (threshold _ hn)
  have hq' : q ≤ 7/10 := by
    interval_cases t <;> norm_num at h hx' <;> linarith only [h,hx']
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hq' _) (Nat.cast_nonneg _)).trans_lt ?_
  interval_cases t <;> norm_num

lemma endpoint {t : ℕ} (ht : 4 ≤ t)
    {q x h : ℝ} (hx : 0 < x) (hqx : x < q)
    (h0 : h ≤ (q-x)^t) (h1 : h+x ≤ q^t)
    (he : (t : ℝ)*q^(t-2) < 2 ∨ 1 < 2*(q-((t : ℝ)-1)*x/2)) :
    (t : ℝ)*x/(1-h/q^t) < 2*q^2 := by
  have hq := hx.trans hqx
  have hpos : 0 < 1-h/q^t := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith only [h1,hx]))
  rw [div_lt_iff₀ hpos]
  rcases he with he|he
  · have hl : x/q^t ≤ 1-h/q^t := by
      rw [le_sub_iff_add_le,← add_div,div_le_one (by positivity)]
      linarith only [h1]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
    rw [← mul_div_assoc,lt_div_iff₀ (by positivity)]
    rw [show q^t = q^(t-2)*q^2 by rw [← pow_add,Nat.sub_add_cancel (by omega)]]
    linarith only [mul_lt_mul_of_pos_right he (show 0 < x*q^2 by positivity)]
  have hv : x/q ≤ 1 := (div_le_one hq).mpr hqx.le
  have hl : h/q^t ≤ (1-x/q)^t := by
    rw [show 1-x/q = (q-x)/q by field_simp,div_pow]
    exact div_le_div_of_nonneg_right h0 (by positivity)
  have hl' := hl.trans (quadratic t (by positivity) hv)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left hl' 1)
    (by positivity : 0 ≤ (2 : ℝ)*q^2))
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  convert! mul_lt_mul_of_pos_left he (mul_pos ht0 hx) using 1
  · ring
  · field_simp
    ring

end ColoringReserve

theorem coloring_profile_row_reserve {t b : ℕ} (ht : 4 ≤ t) (hb : 2 ≤ b) (hbt : b < t)
    {q x h : ℝ} (hx : 0 < x) (hqx : x < q) (hu : q ≤ 1)
    (hx' : 2*(t : ℝ)*x ≤ 1 ∨ t*(1-(q-x)) ≤ 1)
    (h0 : h ≤ (q-x)^t) (h1 : h+x ≤ q^t) :
    (t : ℝ)*x/(1-h/q^t) < b*q^b := by
  have hq := hx.trans hqx
  have ht' : (4 : ℝ) ≤ t := by exact_mod_cast ht
  have h2 : (t : ℝ)*x/(1-h/q^t) < 2*q^2 := by
    apply ColoringReserve.endpoint ht hx hqx h0 h1
    rcases hx' with h|h
    · exact ColoringReserve.two t ht hq hx h
    right
    linarith only [h, hx, hu, mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hu)]
  have hpos : 0 < 1-h/q^t := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith only [h1,hx]))
  have hfull : x/(1-h/q^t) ≤ q^t := by
    rw [div_le_iff₀ hpos,mul_sub,mul_one,mul_div_cancel₀ _ (pow_pos hq t).ne']
    linarith only [h1]
  have hp := coloring_profile_long_scalar t 2 b (by decide) hb hbt q 1
    (x/(1-h/q^t)) hq zero_lt_one (by positivity)
    (by rw [one_pow,mul_one,← mul_div_assoc,Nat.cast_ofNat]; exact h2) hfull
  rw [one_pow,mul_one,← mul_div_assoc] at hp
  exact hp
