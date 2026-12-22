import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040ZonalLowering
import AFTD.Kb.Tcs.Op4040ZonalContact
import AFTD.Kb.Tcs.Op4040ZonalVariation
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial

/-!
# op4040_first_two_signs

Topic: combinatorics   Node: 4edbf95e0734

Provenance: helper lemma. OP-4040, IN-2560. Optimization approach to the signed coefficients in the ordinary spherical design bound of arXiv:2612.00830, for the distance potential question in arXiv:2612.17520. See op4040_nonnegative_low_envelope.

Let d≥2, m≥p≥2. Suppose F maximizes the value at one among nonnegative zonal polynomials of mean one in dimension d through degree m with coefficients nonpositive above p. Then the coefficients at degrees one and two are nonnegative.
-/

open Finset
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
namespace ZonalShift
lemma move (d m j : ℕ) (hd : 2 ≤ d) (hj : j ≤ m) (f w : ℕ → ℝ)
    (hw : ∀ k < j, w k = 0) (z : ℝ) :
    spherical_zonal_series d m (fun k =>
      (if k+j ≤ m then f (k+j)*w (k+j) else 0) - f k * w k) z =
    ∑ k ∈ range (m+1), f k * w k * (spherical_zonal_term d (k-j) z-spherical_zonal_term d k z) := by
  simp only [spherical_zonal_series_eq_sum_term,sub_mul,mul_sub,sum_sub_distrib]
  congr 1
  let A := fun k => f k * w k * spherical_zonal_term d (k-j) z
  have emp : (∑ k ∈ range j, A k) = 0 := by
    apply sum_eq_zero
    intro k hk
    simp [A,hw k (mem_range.mp hk)]
  have spl := sum_range_add A j (m+1-j)
  rw [emp,zero_add,show j+(m+1-j)=m+1 by omega] at spl
  apply Eq.trans _ spl.symm
  rw [←sum_subset (s₁:=range (m+1-j)) (s₂:=range (m+1))
    (range_mono (by omega)) (f:=fun k => (if k+j ≤ m then f (k+j)*w (k+j) else 0) *
      spherical_zonal_term d k z) (by
      intro k hk h
      simp only [mem_range] at h
      rw [if_neg (by omega),zero_mul])]
  refine sum_congr rfl fun k hk => ?_
  rw [if_pos (by have := mem_range.mp hk;omega)]
  simp [A,add_comm j k]

lemma vanish (d m : ℕ) (hd : 2 ≤ d) (f : ℕ → ℝ)
    (hf : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (z : ℝ) (hz : |z| ≤ 1) (h : spherical_zonal_series d m f z=0) :
    (∑ k ∈ range (m+1), f k * (k:ℝ) * spherical_zonal_term d (k-1) z) =
      z * ∑ k ∈ range (m+1), f k * (k:ℝ) * spherical_zonal_term d k z := by
  let Z := spherical_zonal_term d
  let U := fun t => ∑ k ∈ range (m+1), f k*Z k t
  let w := ∑ k ∈ range (m+1), f k * deriv (Z k) z
  have dd : HasDerivAt U w z :=
    HasDerivAt.fun_sum (u := range (m+1)) fun k _ => ((smooth d k z).hasDerivAt).const_mul (f k)
  have a : (1-z^2)*w=0 := by
    rcases hz.eq_or_lt with eq|lt
    · rw [←sq_abs z,eq]; ring
    have lm : IsLocalMin U z := by
      filter_upwards [Ioo_mem_nhds (abs_lt.mp lt).1 (abs_lt.mp lt).2] with x hx
      exact h.le.trans (hf x (abs_le.mpr ⟨hx.1.le,hx.2.le⟩))
    rw [←dd.deriv,lm.deriv_eq_zero,mul_zero]
  apply sub_eq_zero.mp
  refine Eq.trans ?_ a
  unfold w
  rw [mul_sum,←sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold Z
  linear_combination - f k * (op4040_zonal_lowering d hd k z).1

noncomputable def dropRate (d k : ℕ) : ℝ :=
  if 2 ≤ k then (k:ℝ)*(k-1)/(2*k+d-4) else 0

lemma signRate (d k : ℕ) (hd : 2 ≤ d) : 0 ≤ dropRate d k := by
  have dr : (2:ℝ) ≤ d := by exact_mod_cast hd
  unfold dropRate
  split
  · rename_i hk
    have kr : (2:ℝ) ≤ k := by exact_mod_cast hk
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  exact le_rfl

lemma jump (d k : ℕ) (hd : 2 ≤ d) (z : ℝ) :
    dropRate d k*(spherical_zonal_term d (k-2) z-spherical_zonal_term d k z) =
      (k:ℝ)*(z*spherical_zonal_term d (k-1) z-spherical_zonal_term d k z) := by
  rcases k with _|k
  · simp [dropRate]
  have h := (op4040_zonal_lowering d hd k z).2
  cases k with
  | zero =>
    have h1 : spherical_zonal_term d 1 z = z := by
      have dr : (2:ℝ) ≤ d := by exact_mod_cast hd
      have nz : 1+((d:ℝ)-3)/2 ≠ 0 := by linarith
      unfold spherical_zonal_term
      dsimp only
      rw [div_eq_iff (DualSweep.upper 1 _ _ (by linarith)).ne']
      norm_num [shifted_jacobi_polynomial,Finset.sum_range_succ,Ring.choose_one_right]
      <;> ring
    simp [dropRate,h1,(spherical_zonal_term_one d 0 hd).2]
  | succ k =>
    have dr : (2:ℝ) ≤ d := by exact_mod_cast hd
    rw [dropRate,if_pos (by omega)]
    simp only [Nat.add_sub_cancel,Nat.succ_sub_one,Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    push_cast at *
    have v : 0 < 2*((k:ℝ)+1+1)+d-4 := by linarith [(Nat.cast_nonneg (α:=ℝ) k)]
    rw [div_mul_eq_mul_div,div_eq_iff v.ne']
    linear_combination ((k:ℝ)+1+1) * h
end ZonalShift

open ZonalShift in
theorem op4040_first_two_signs (d p m : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p) (hm : p ≤ m)
    (f : ℕ → ℝ) (hf : f 0 = 1)
    (ht : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (best : ∀ g : ℕ → ℝ, g 0 = 1 → (∀ k : ℕ, p < k → k ≤ m → g k ≤ 0) →
      (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m g z) →
      spherical_zonal_series d m g 1 ≤ spherical_zonal_series d m f 1) :
    0 ≤ f 1 ∧ 0 ≤ f 2 := by
  have main (j : ℕ) (jm : j ≤ m) (w : ℕ → ℝ) (hw : ∀ k < j, w k=0)
      (z0 : w 0=0) (pw : 0 < w j) (nw : ∀ k, 0 ≤ w k)
      (good : ∀ z : ℝ, |z| ≤ 1 → spherical_zonal_series d m f z=0 →
        0 ≤ ∑ k ∈ range (m+1), f k * w k *
          (spherical_zonal_term d (k-j) z-spherical_zonal_term d k z)) : 0 ≤ f j := by
    let g (k : ℕ) := (if k+j ≤ m then f (k+j)*w (k+j) else 0)-f k*w k
    have tail (k : ℕ) (pk : p<k) (km : k ≤ m) (e : f k=0) : g k ≤ 0 := by
      simp only [g,e,zero_mul,sub_zero]
      split
      · exact mul_nonpos_of_nonpos_of_nonneg (ht _ (by omega) (by assumption)) (nw _)
      exact le_rfl
    have zero : spherical_zonal_series d m g 1 = 0 := by
      unfold g
      rw [move d m j hd jm f w hw]
      apply sum_eq_zero
      intro k hk
      rw [(spherical_zonal_term_one d _ hd).1,(spherical_zonal_term_one d _ hd).1,sub_self,mul_zero]
    have a := op4040_zonal_variation d p m hd f hf ht hF best g tail zero (fun z hz e => by
      unfold g
      rw [move d m j hd jm f w hw]
      exact good z hz e)
    simpa only [g,zero_add,if_pos jm,z0,mul_zero,sub_zero,mul_nonneg_iff_of_pos_right pw] using a
  constructor
  · apply main 1 (by omega) (fun k => (k:ℝ)) (by intro k hk;simp [show k=0 by omega])
      (by simp) (by simp) (fun k => by positivity)
    intro z hz he
    simp only [mul_sub,sum_sub_distrib]
    rw [vanish d m hd f hF z hz he]
    have h := op4040_zonal_contact d m hd f hF z hz he
    exact sub_nonneg.mpr (by simpa only [one_mul] using mul_le_mul_of_nonpos_right (abs_le.mp hz).2 h)
  apply main 2 (by omega) (dropRate d) (fun k hk => by simp [dropRate,not_le.mpr hk])
      (by simp [dropRate]) (by
        have dr : (2:ℝ) ≤ d := by exact_mod_cast hd
        rw [dropRate,if_pos le_rfl]
        push_cast
        exact div_pos (by norm_num) (by linarith)) (fun k => signRate d k hd)
  intro z hz he
  have g (k : ℕ) : f k * dropRate d k * (spherical_zonal_term d (k-2) z-spherical_zonal_term d k z) =
      z * (f k * k * spherical_zonal_term d (k-1) z) - f k * k * spherical_zonal_term d k z := by
    rw [mul_assoc,jump d k hd z]
    ring
  simp only [g,sum_sub_distrib,← mul_sum]
  rw [vanish d m hd f hF z hz he,←mul_assoc,←sq]
  have h := op4040_zonal_contact d m hd f hF z hz he
  have sqz : z^2 ≤ 1 := by nlinarith [(abs_le.mp hz).1,(abs_le.mp hz).2]
  exact sub_nonneg.mpr (by simpa only [one_mul] using mul_le_mul_of_nonpos_right sqz h)
