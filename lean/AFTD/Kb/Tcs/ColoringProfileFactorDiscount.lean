import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge
import AFTD.Kb.Tcs.ColoringProfilePairCharge
import AFTD.Kb.Tcs.ColoringProfileDualRadial
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Tcs.F

/-!
# coloring_profile_factor_discount

Topic: information   Node: 27b6f7660ba4

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

For positive row loads x on a nonempty finite B, let s>0, s+x≤1 and let s+a with a>0 be the harmonic mean of s+x. For D≥X−sum x on B the discount φ(D) divided by the product of row factors is at most φ(X−|B|a)/(s+a)^|B|.
-/

namespace ColoringFactor
open Finset

lemma log_curve :
    ConcaveOn ℝ (Set.Ici 1) (fun u : ℝ => Real.log u + u⁻¹/2) := by
  let F (u : ℝ) := Real.log u + u⁻¹/2
  let D := Set.Ici (1 : ℝ)
  have hp (u : ℝ) (hu : u ∈ D) : 0 < u := zero_lt_one.trans_le hu
  have hd (u) (hu : u ∈ D) : HasDerivAt F (u⁻¹-(u⁻¹)^2/2) u := by
    have h := hp u hu
    convert! (Real.hasDerivAt_log h.ne').add ((hasDerivAt_id' u).inv h.ne' |>.div_const (2 : ℝ)) using 1
    field_simp
    ring
  have hdiff : DifferentiableOn ℝ F D := fun u hu => (hd u hu).differentiableAt.differentiableWithinAt
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici _) hdiff.continuousOn (hdiff.mono interior_subset)
  intro x hx y hy hxy
  have hx' := interior_subset hx
  have hy' := interior_subset hy
  rw [(hd y hy').deriv,(hd x hx').deriv]
  have hl : y⁻¹ ≤ x⁻¹ := inv_anti₀ (hp _ hx') hxy
  have hu : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx'
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 2-x⁻¹-y⁻¹ by linarith only [hl,hu])]

lemma log_estimate {ι : Type} (B : Finset ι) (hb : 0 < B.card) (d : ι → ℝ)
    (hd : ∀ i ∈ B, 0 < d i) (hl : ∀ i ∈ B, d i ≤ 1)
    {q : ℝ} (hq : 0 < q) (hmean : (∑ i ∈ B, (d i)⁻¹)*q = B.card) :
    Real.log (q^B.card) + ((∑ i ∈ B, d i)-B.card*q)/2 ≤ Real.log (∏ i ∈ B, d i) := by
  have hb' : (0 : ℝ) < B.card := by exact_mod_cast hb
  have hmem (i) (hi : i ∈ B) : (d i)⁻¹ ∈ Set.Ici (1 : ℝ) :=
    (one_le_inv₀ (hd _ hi)).mpr (hl _ hi)
  have ht := log_curve.le_map_sum
    (w := fun _ : ι => (B.card : ℝ)⁻¹) (fun _ _ => by positivity) (by simp [hb.ne']) hmem
  have hav : (B.card : ℝ)⁻¹ * (∑ i ∈ B, (d i)⁻¹) = q⁻¹ := by
    apply (mul_left_cancel₀ hb'.ne')
    rw [← mul_assoc,mul_inv_cancel₀ hb'.ne',one_mul]
    exact (eq_div_iff hq.ne').mpr hmean |>.trans (div_eq_mul_inv _ _)
  simp only [smul_eq_mul,← mul_sum,hav,inv_inv,Real.log_inv] at ht
  rw [Real.log_pow,Real.log_prod (fun i h => (hd i h).ne')]
  have hu := mul_le_mul_of_nonneg_left ht hb'.le
  rw [← mul_assoc,mul_inv_cancel₀ hb'.ne',one_mul,sum_add_distrib,sum_neg_distrib,
    ← sum_div] at hu
  linarith only [hu]

end ColoringFactor

open Finset in
theorem coloring_profile_factor_discount {ι : Type} (B : Finset ι) (hb : 0 < B.card)
    (x : ι → ℝ) {s a D X : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hx : ∀ i ∈ B, 0 < x i) (hl : ∀ i ∈ B, s+x i ≤ 1)
    (hmean : (∑ i ∈ B, (s+x i)⁻¹)*(s+a) = B.card)
    (hD : X-(∑ i ∈ B, x i) ≤ D) :
    ColoringHarmonic.phi D / (∏ i ∈ B, (s+x i)) ≤
      ColoringHarmonic.phi (X-B.card*a) / (s+a)^B.card := by
  let d (i) := s+x i
  have hd (i) (hi : i ∈ B) : 0 < d i := add_pos hs (hx i hi)
  have hq := add_pos hs ha
  have h1 := ColoringFactor.log_estimate B hb d hd hl hq hmean
  have hsl : (B.card : ℝ)*a ≤ ∑ i ∈ B, x i := by
    have hh (i) (hi : i ∈ B) : 2*(s+a) ≤ s+x i + (s+x i)⁻¹*(s+a)^2 := by
      have := hd i hi
      unfold d at this
      field_simp
      nlinarith only [sq_nonneg (x i-a)]
    have h := sum_le_sum hh
    rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,
      sq,← mul_assoc _ (s+a) (s+a),hmean] at h
    linarith only [h]
  have hphi := ColoringHarmonic.shifted_mono (sub_le_sub_left hsl X)
  have hp : 0 < ∏ i ∈ B, d i := prod_pos hd
  have hF := ColoringRadial.phi_nonneg (X-B.card*a)
  have h2 : (s+a)^B.card * Real.exp ((X-B.card*a)/2) ≤
      (∏ i ∈ B, d i) * Real.exp ((X-∑ i ∈ B, x i)/2) := by
    have he : (∑ i ∈ B, d i) = B.card*s + ∑ i ∈ B, x i := by
      unfold d
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    rw [he] at h1
    have h := Real.exp_le_exp.mpr (show Real.log ((s+a)^B.card)+(X-B.card*a)/2 ≤
        Real.log (∏ i ∈ B, d i)+(X-∑ i ∈ B, x i)/2 by linarith only [h1])
    rwa [Real.exp_add,Real.exp_add,Real.exp_log (by positivity),Real.exp_log hp] at h
  refine (div_le_div_of_nonneg_right (ColoringPairs.anti hD) hp.le).trans ?_
  change ColoringHarmonic.phi (X-∑ i ∈ B, x i)/(∏ i ∈ B, d i) ≤ _
  rw [div_le_div_iff₀ hp (by positivity)]
  apply le_of_mul_le_mul_right _ (Real.exp_pos ((X-∑ i ∈ B, x i)/2))
  linarith only [mul_le_mul_of_nonneg_right hphi (show 0 ≤ (s+a)^B.card by positivity),
    mul_le_mul_of_nonneg_left h2 hF]
