import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.Op4040ZonalLowering

/-!
# op4040_reflected_shift_obstruction

Topic: combinatorics   Node: cbf6cb778007

Provenance: helper lemma. OP-4040, IN-2560. Proposed variations of the ordinary design LP in arXiv:2612.00830 for use with the unequal-radius transfer. Experiments 73480, 73567 and 73585 through 73588. See the tool design_point_variation.

In every dimension d≥3 there is a nonnegative normalized zonal polynomial F through degree three, positive in its first two coefficients and negative in the third, and a zero of F on the interval such that every reflected shift sending the constant to zero and modes of degrees k=1,2,3 to a_k times the difference of modes of degrees 3−k and k gives a strictly negative value there whenever a_3 is positive. The first two rates are arbitrary.
-/

set_option maxHeartbeats 2800000
set_option maxRecDepth 4000
open Finset
namespace ZonalShift

lemma firstThree (d : ℕ) (hd : 3 ≤ d) (z : ℝ) :
    spherical_zonal_term d 1 z = z ∧
    ((d:ℝ)-1)*spherical_zonal_term d 2 z = d*z^2-1 ∧
    ((d:ℝ)-1)*spherical_zonal_term d 3 z = (d+2)*z^3-3*z := by
  have dr : (3:ℝ) ≤ d := by exact_mod_cast hd
  have h (k) := (op4040_zonal_lowering d (by omega) k z).2
  have h1 : spherical_zonal_term d 1 z = z := by
    have e := h 0
    norm_num [(spherical_zonal_term_one d 0 (by omega)).2] at e
    exact sub_eq_zero.mp (e.resolve_left (by linarith))
  have h2 : ((d:ℝ)-1)*spherical_zonal_term d 2 z = d*z^2-1 := by
    have e := h 1
    norm_num [h1,(spherical_zonal_term_one d 0 (by omega)).2] at e
    linear_combination e
  refine ⟨h1,h2,?_⟩
  have e := h 2
  norm_num [h1] at e
  apply mul_left_cancel₀ (show (d:ℝ)≠0 by linarith)
  linear_combination ((d:ℝ)-1)*e + ((d:ℝ)+2)*z*h2

end ZonalShift

theorem op4040_reflected_shift_obstruction (d : ℕ) (hd : 3 ≤ d) :
    ∃ f : ℕ → ℝ, f 0 = 1 ∧ 0 < f 1 ∧ 0 < f 2 ∧ f 3 < 0 ∧
      (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d 3 f z) ∧
      ∃ z : ℝ, |z| ≤ 1 ∧ spherical_zonal_series d 3 f z = 0 ∧
        ∀ a : ℕ → ℝ, 0 < a 3 →
          (∑ k ∈ range 3, f (k+1) * a (k+1) * (spherical_zonal_term d (2-k) z -
            spherical_zonal_term d (k+1) z)) < 0 := by
  let D : ℝ := d
  have dr : 3 ≤ D := by unfold D; exact_mod_cast hd
  have pd : 0 < D := by linarith
  have pe : 0 < D-1 := by linarith
  let f (k : ℕ) := if k=0 then (1:ℝ) else if k=1 then (D^2+7*D-2)/(2*D*(D+2))
    else if k=2 then (D-1)^2/D else -(D*(D-1)/(2*(D+2)))
  have p1 : 0 < f 1 := by
    norm_num [f]
    exact div_pos (by nlinarith) (by positivity)
  have p2 : 0 < f 2 := by norm_num [f]; positivity
  have p3 : f 3 < 0 := by norm_num [f]; positivity
  have val (z : ℝ) : spherical_zonal_series d 3 f z = (1+D*z)^2*(2-z)/(2*D) := by
    obtain ⟨h1,h2,h3⟩ := ZonalShift.firstThree d hd z
    have e2 : spherical_zonal_term d 2 z = (D*z^2-1)/(D-1) :=
      (eq_div_iff pe.ne').mpr ((mul_comm _ _).trans h2)
    have e3 : spherical_zonal_term d 3 z = ((D+2)*z^3-3*z)/(D-1) :=
      (eq_div_iff pe.ne').mpr ((mul_comm _ _).trans h3)
    norm_num [spherical_zonal_series_eq_sum_term,sum_range_succ,f,h1,e2,e3,
      (spherical_zonal_term_one d 0 (by omega)).2]
    field_simp
    <;> ring
  refine ⟨f,by simp [f],p1,p2,p3,fun z hz => ?_,-1/D,?_,?_,?_⟩
  · rw [val]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [(abs_le.mp hz).2])) (by positivity)
  · rw [abs_div,abs_of_pos pd,div_le_iff₀ pd]
    norm_num
    linarith
  · rw [val,show 1+D*(-1/D)=0 by field_simp;ring]; ring
  intro a pa
  obtain ⟨h1,h2,h3⟩ := ZonalShift.firstThree d hd (-1/D)
  have e2 : spherical_zonal_term d 2 (-1/D) = -1/D := by
    apply mul_left_cancel₀ pe.ne'
    rw [show (D-1)*spherical_zonal_term d 2 (-1/D) = D*(-1/D)^2-1 from h2]
    field_simp
    <;> ring
  have e3 : 0 < 1-spherical_zonal_term d 3 (-1/D) := by
    have h : 1-spherical_zonal_term d 3 (-1/D) = (D-2)*(D+1)^2/D^3 := by
      apply mul_left_cancel₀ pe.ne'
      rw [mul_sub,show (D-1)*spherical_zonal_term d 3 (-1/D) =
        (D+2)*(-1/D)^3-3*(-1/D) from h3]
      field_simp
      <;> ring
    rw [h]
    have : 0 < D-2 := by linarith
    positivity
  norm_num [sum_range_succ,h1,e2,(spherical_zonal_term_one d 0 (by omega)).2]
  linarith [mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos p3 pa) e3]
