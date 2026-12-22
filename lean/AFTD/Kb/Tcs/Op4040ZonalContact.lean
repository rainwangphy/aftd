import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040DecayingAngularTransport
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm

/-!
# op4040_zonal_contact

Topic: combinatorics   Node: 8a82ca89f6dd

Provenance: helper lemma. OP-4040, IN-2560. Optimization approach to the signed coefficients in the ordinary spherical design bound of arXiv:2612.00830, for the distance potential question in arXiv:2612.17520. See op4040_nonnegative_low_envelope.

For d≥2 let F be a zonal series nonnegative on the closed interval from minus one to one. At each zero there, multiplying the coefficients by their degrees gives a series with value at most zero.
-/

set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

open Finset Real Filter Topology in
theorem op4040_zonal_contact (d m : ℕ) (hd : 2 ≤ d) (f : ℕ → ℝ)
    (hf : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (z : ℝ) (hz : |z| ≤ 1) (hzero : spherical_zonal_series d m f z = 0) :
    (∑ k ∈ range (m+1), f k * (k:ℝ) * spherical_zonal_term d k z) ≤ 0 := by
  have dr : (2:ℝ) ≤ d := by exact_mod_cast hd
  let A (k : ℕ) (c : ℝ) := √((k:ℝ)*(k+d-2)+c)
  let S (c : ℝ) := ∑ k ∈ range (m+1), f k * (-(A k c)) * spherical_zonal_term d k z
  have pos (c : ℝ) (hc : 0<c) : 0 ≤ S c := by
    let V (k : ℕ) (t : ℝ) := exp (-A k c*(t-1))
    let W (k : ℕ) (t : ℝ) := -A k c * V k t
    have dv (k : ℕ) (t : ℝ) : HasDerivAt (V k) (W k t) t := by
      simpa [V,W,mul_comm] using ((((hasDerivAt_id' t).sub_const 1).const_mul (-A k c)).exp)
    have dw (k : ℕ) (t : ℝ) :
        HasDerivAt (W k) (((k:ℝ)*(k+d-2)+c)*V k t) t := by
      convert! (dv k t).const_mul (-A k c) using 1
      unfold W A
      rw [←mul_assoc,neg_mul_neg,←sq,sq_sqrt (by
        exact add_nonneg (mul_nonneg (by positivity) (by linarith [(Nat.cast_nonneg (α:=ℝ) k)])) hc.le)]
    have go (y : ℝ) (hy : 1 ≤ y) :=
      op4040_decaying_angular_transport d m hd V W (fun _ => c) (fun _ _ => hc)
        (fun _ _ _ _ => exp_pos _) (fun k _ r t _ rt => exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (by linarith : r-1 ≤ t-1) (neg_nonpos.mpr (sqrt_nonneg _))))
        (fun k _ t _ => dv k t) (fun k _ t _ => dw k t) f hf 1 y one_pos hy z hz
    let F (t) := ∑ k ∈ range (m+1), f k * V k t * spherical_zonal_term d k z
    have e (k) : V k 1 = 1 := by simp [V]
    have dd : HasDerivAt F (S c) 1 := by
      refine HasDerivAt.fun_sum (u := range (m+1)) fun k _ => ?_
      simpa only [W,e,mul_one] using ((dv k 1).const_mul (f k)).mul_const (spherical_zonal_term d k z)
    have hh : F 1 = 0 := by simpa only [F,e,mul_one,spherical_zonal_series_eq_sum_term] using hzero
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp dd).2
    filter_upwards [self_mem_nhdsWithin] with y hy
    change 1 < y at hy
    rw [slope_def_field,hh,sub_zero]
    exact div_nonneg (by simpa only [F,e,div_one] using go y hy.le) (sub_nonneg.mpr hy.le)
  let b := ((d:ℝ)-2)/2
  have cs : Continuous S := by unfold S A; fun_prop
  have low : 0 ≤ S (b^2) := by
    apply ge_of_tendsto ((cs.continuousAt (x := b^2)).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi (b^2))))
    filter_upwards [self_mem_nhdsWithin] with t ht using pos t ((sq_nonneg b).trans_lt ht)
  have a (k : ℕ) : A k (b^2) = k+b := by
    rw [show A k (b^2)=√(((k:ℝ)+b)^2) by unfold A b;congr 1;ring,
      sqrt_sq (by unfold b;linarith [(Nat.cast_nonneg (α:=ℝ) k)])]
  rw [spherical_zonal_series_eq_sum_term] at hzero
  have e : S (b^2) = -(∑ k ∈ range (m+1), f k * (k:ℝ) * spherical_zonal_term d k z) -
      b * ∑ k ∈ range (m+1), f k * spherical_zonal_term d k z := by
    rw [←sum_neg_distrib,mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [a]
    ring
  rw [e,hzero,mul_zero,sub_zero] at low
  exact neg_nonneg.mp low
