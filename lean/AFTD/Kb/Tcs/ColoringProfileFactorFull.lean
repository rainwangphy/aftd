import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileFactorTangent
import AFTD.Kb.Tcs.G

/-!
# coloring_profile_factor_full

Topic: information   Node: 0df7a0d36eda

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

Let B be a finite set, t≥4 an integer, s,a positive and k a slope for t and 1−s. Suppose 0≤M≤51/50. For positive x_i≤(s+x_i)^t on B suppose the mean of x_i/(s+x_i) is a/(s+a), in the cross-multiplied sense. Let C sum (1+k(t x_i/(s+x_i)−M))/(t x_i) on B. Then (1−kM)|B|≤t(s+a)^t C (1−k min(M,ta/(s+a))).
-/

def coloring_profile_factor_slope (t : ℕ) (R k : ℝ) : Prop :=
  0 ≤ k ∧ k*(51/50) < 1 ∧ 2*k*t ≤ (t : ℝ)-1 ∧
  (1-(51/50)/(t : ℝ))^t+(51/50)*(1-(51/50)/(t : ℝ))^(t-1)/(1-k*(51/50)) ≤ 1 ∧
  2 < (t : ℝ)*R ∧ 1/((t : ℝ)*R-51/50)+k/(1-k*(51/50)) < 1 ∧
  ∀ x : ℝ, 0 < x → x ≤ R → (t : ℝ)*x < 2*(1-R+x)^2*(1+k*(t*(x/(1-R+x))-51/50))

namespace ColoringFactor

noncomputable def g (t : ℕ) (k M s x : ℝ) :=
  (1+k*(t*(x/(s+x))-M))/((t : ℝ)*x)

lemma full_point {t : ℕ} (ht : 4 ≤ t) {k M N s x : ℝ}
    (hk : 0 ≤ k) (hk' : k*(51/50) < 1) (hM : M ≤ 51/50) (hN : N ≤ M) (hs : 0 < s)
    (hx : 0 < x) (hx' : x ≤ (s+x)^t) :
    let y := (t : ℝ)*(x/(s+x))
    (1-k*M)*((1+k*(y-N))*(1-y/t)^t) ≤
      g t k M s x * t * s^t * (1-k*N) := by
  intro y
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hy : 0 ≤ y := by unfold y; positivity
  have h1 : 0 < 1-k*M := sub_pos.mpr ((mul_le_mul_of_nonneg_left hM hk).trans_lt hk')
  have h2 := h1.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hN hk) 1)
  have h3 : 0 < 1+k*(y-M) := by linarith only [h1,mul_nonneg hk hy]
  have he : 1-y/t = s/(s+x) := by unfold y; field_simp; ring
  rw [he,div_pow]
  have hl : (1-k*M)*(1+k*(y-N)) ≤ (1+k*(y-M))*(1-k*N) := by
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg k) hy) (sub_nonneg.mpr hN)]
  calc
    _ = (1-k*M)*(1+k*(y-N))*(s^t/(s+x)^t) := by ring
    _ ≤ (1+k*(y-M))*(1-k*N)*(s^t/x) := mul_le_mul hl
      (div_le_div_of_nonneg_left (by positivity) hx hx') (by positivity) (by positivity)
    _ = _ := by unfold g y; field_simp

end ColoringFactor

open Finset in
theorem coloring_profile_factor_full {ι : Type} (B : Finset ι) (x : ι → ℝ)
    {t : ℕ} (ht : 4 ≤ t) {s a k M : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hk : coloring_profile_factor_slope t (1-s) k)
    (hM0 : 0 ≤ M) (hM : M ≤ 51/50) (hpos : ∀ i ∈ B, 0 < x i) (hcore : ∀ i ∈ B, x i ≤ (s+x i)^t)
    (he : (∑ i ∈ B, x i/(s+x i)) = B.card*(a/(s+a))) :
    let m := (t : ℝ)*(a/(s+a))
    let C := ∑ i ∈ B, ColoringFactor.g t k M s (x i)
    (1-k*M)*B.card ≤ (t : ℝ)*(s+a)^t*C*(1-k*min M m) := by
  intro m C
  obtain ⟨hk0,hk1,hk2,hend,_⟩ := hk
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hmp : 0 ≤ m := by unfold m; positivity
  have hm : m ≤ t := mul_le_of_le_one_right ht0.le
    ((div_le_one (add_pos hs ha)).mpr (by linarith))
  have h1 : 0 < 1-k*M := sub_pos.mpr ((mul_le_mul_of_nonneg_left hM hk0).trans_lt hk1)
  let N := min M m
  have hN : N ≤ M := min_le_left _ _
  have hn : N ≤ m := min_le_right _ _
  let y (i) := (t : ℝ)*(x i/(s+x i))
  let D := (1-m/t)^(t-1)*(k*(1-m/t)-(1+k*(m-N)))
  have hsum : (∑ i ∈ B, y i) = B.card*m := by
    unfold y m
    rw [← mul_sum,he]
    ring
  have hn0 : 0 ≤ N := le_min hM0 hmp
  have hpt (i) (hi : i ∈ B) :
      (1-k*M)*((s/(s+a))^t + D*(y i-m)) ≤
        ColoringFactor.g t k M s (x i) * t * s^t * (1-k*N) := by
    have hxi := hpos i hi
    have hy : 0 ≤ y i := by unfold y; positivity
    have hy' : y i ≤ t := mul_le_of_le_one_right ht0.le
      ((div_le_one (add_pos hs hxi)).mpr (by linarith))
    have htan := coloring_profile_factor_tangent ht hk0 hk1 hk2 hend hn0 (hN.trans hM) hn hm hy hy'
    refine le_trans ?_ (ColoringFactor.full_point ht hk0 hk1 hM hN hs hxi (hcore i hi))
    apply mul_le_mul_of_nonneg_left _ h1.le
    refine le_trans (add_le_add_left ?_ _) htan
    change (s/(s+a))^t ≤ (1+k*(m-N))*(1-m/t)^t
    rw [show 1-m/t = s/(s+a) by unfold m; field_simp; ring]
    exact le_mul_of_one_le_left (by positivity) (by linarith only [mul_nonneg hk0 (sub_nonneg.mpr hn)])
  have htot := sum_le_sum hpt
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_sub_distrib,hsum,
    sum_const,nsmul_eq_mul,sub_self,mul_zero,add_zero,← sum_mul,← sum_mul,← sum_mul] at htot
  rw [div_pow] at htot
  have hp := pow_pos hs t
  have hp' := pow_pos (add_pos hs ha) t
  apply le_of_mul_le_mul_right _ hp
  have hmul := mul_le_mul_of_nonneg_right htot hp'.le
  rw [mul_assoc (1-k*M),mul_assoc (B.card : ℝ),div_mul_cancel₀ _ hp'.ne'] at hmul
  change (1-k*M)*B.card*s^t ≤ (t : ℝ)*(s+a)^t*C*(1-k*N)*s^t
  unfold C
  linarith only [hmul]
