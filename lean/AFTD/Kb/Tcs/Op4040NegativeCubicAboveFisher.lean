import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.Op4040ZonalLowering
import AFTD.Kb.Tcs.SphericalDesignFisherNumber

/-!
# op4040_negative_cubic_above_fisher

Topic: combinatorics   Node: 6307345267d6

Provenance: helper lemma. OP-4040, IN-2827. Exact witness for the numerical observation in session IN-2573, experiment 73886, using the ordinary design program of arXiv:2612.00830 and the classical design bound as in arXiv:2612.17520. Recovered at cutoff sixteen in experiments 79995, 79999 and 80002.

In dimension 20 at strength 12 a nonnegative mean-one zonal polynomial of degree at most 16 with nonpositive coefficients above degree 12 has a strictly negative degree-three coefficient and a value at one greater than the Fisher bound. Consequently, comparison with the Fisher bound alone does not establish the cubic sign conjecture for optimizers.
-/

set_option maxHeartbeats 3200000
set_option maxRecDepth 3600
open Finset
namespace DesignFloor

noncomputable def coef : ℕ → ℝ
  | 0 => 1
  | 2 => 13192289 / 134089
  | 3 => -38 / 134089
  | 4 => 243215011 / 134089
  | 6 => 1860866612 / 134089
  | 8 => 7330043765 / 134089
  | 10 => 15486769584 / 134089
  | 12 => 15004045056 / 134089
  | 16 => -7898542080 / 134089
  | _ => 0

noncomputable def squareRoot (x : ℝ) := 512*x^7 - 288*x^5 + 39*x^3 - x

lemma recZ (x : ℝ) (k : ℕ) : spherical_zonal_term 20 (k+2) x =
    ((2*(k:ℝ)+20)*x*spherical_zonal_term 20 (k+1) x -
      (k+1)*spherical_zonal_term 20 k x)/(k+19) := by
  have h := (op4040_zonal_lowering 20 (by decide) (k+1) x).2
  norm_num at h
  apply (eq_div_iff (by positivity)).mpr
  linear_combination h

lemma expansion (x : ℝ) :
    134089 * spherical_zonal_series 20 16 coef x =
      155584*(11-8*x^2)*(squareRoot x)^2 +
        (1-x)*(11*(2*x+1)^2+27) := by
  have z0 : spherical_zonal_term 20 0 x = 1 :=
    congrFun (spherical_zonal_term_one 20 0 (by decide)).2 x
  have z1 : spherical_zonal_term 20 1 x = x := by
    have h := (op4040_zonal_lowering 20 (by decide) 0 x).2
    norm_num [z0] at h
    linarith
  have z2 : spherical_zonal_term 20 2 x =
      20*x^2/19 - 1/19 := by
    have h := recZ x 0
    norm_num at h
    rw [h,z1,z0]
    ring1
  have z3 : spherical_zonal_term 20 3 x =
      22*x^3/19 - 3*x/19 := by
    have h := recZ x 1
    norm_num at h
    rw [h,z2,z1]
    ring1
  have z4 : spherical_zonal_term 20 4 x =
      176*x^4/133 - 44*x^2/133 + 1/133 := by
    have h := recZ x 2
    norm_num at h
    rw [h,z3,z2]
    ring1
  have z5 : spherical_zonal_term 20 5 x =
      208*x^5/133 - 80*x^3/133 + 5*x/133 := by
    have h := recZ x 3
    norm_num at h
    rw [h,z4,z3]
    ring1
  have z6 : spherical_zonal_term 20 6 x =
      832*x^6/437 - 3120*x^4/3059 + 360*x^2/3059 - 5/3059 := by
    have h := recZ x 4
    norm_num at h
    rw [h,z5,z4]
    ring1
  have z7 : spherical_zonal_term 20 7 x =
      1040*x^7/437 - 728*x^5/437 + 130*x^3/437 - 5*x/437 := by
    have h := recZ x 5
    norm_num at h
    rw [h,z6,z5]
    ring1
  have z8 : spherical_zonal_term 20 8 x =
      6656*x^8/2185 - 5824*x^6/2185 + 1456*x^4/2185 - 104*x^2/2185 + 1/2185 := by
    have h := recZ x 6
    norm_num at h
    rw [h,z7,z6]
    ring1
  have z9 : spherical_zonal_term 20 9 x =
      8704*x^9/2185 - 9216*x^7/2185 + 3024*x^5/2185 - 336*x^3/2185 + 9*x/2185 := by
    have h := recZ x 7
    norm_num at h
    rw [h,z8,z7]
    ring1
  have z10 : spherical_zonal_term 20 10 x =
      34816*x^10/6555 - 8704*x^8/1311 + 3584*x^6/1311 - 560*x^4/1311 + 28*x^2/1311 - 1/6555 := by
    have h := recZ x 8
    norm_num at h
    rw [h,z9,z8]
    ring1
  have z11 : spherical_zonal_term 20 11 x =
      17408*x^11/2415 - 95744*x^9/9177 + 47872*x^7/9177 - 1408*x^5/1311 + 110*x^3/1311 - 11*x/6555 := by
    have h := recZ x 9
    norm_num at h
    rw [h,z10,z9]
    ring1
  have z12 : spherical_zonal_term 20 12 x =
      139264*x^12/14007 - 382976*x^10/23345 + 861696*x^8/88711 - 95744*x^6/38019 + 3520*x^4/12673 - 132*x^2/12673 + 11/190095 := by
    have h := recZ x 10
    norm_num at h
    rw [h,z11,z10]
    ring1
  have z13 : spherical_zonal_term 20 13 x =
      139264*x^13/10005 - 1810432*x^11/70035 + 1244672*x^9/70035 - 2489344*x^7/443555 + 155584*x^5/190095 - 9152*x^3/190095 + 143*x/190095 := by
    have h := recZ x 11
    norm_num at h
    rw [h,z12,z11]
    ring1
  have z14 : spherical_zonal_term 20 14 x =
      6127616*x^14/310155 - 12673024*x^12/310155 + 9957376*x^10/310155 - 1244672*x^8/103385 + 4356352*x^6/1964315 - 1089088*x^4/5892945 + 32032*x^2/5892945 - 143/5892945 := by
    have h := recZ x 12
    norm_num at h
    rw [h,z13,z12]
    ring1
  have z15 : spherical_zonal_term 20 15 x =
      382976*x^15/13485 - 1340416*x^13/20677 + 1188096*x^11/20677 - 1555840*x^9/62031 + 116688*x^7/20677 - 1225224*x^5/1964315 + 34034*x^3/1178589 - 143*x/392863 := by
    have h := recZ x 13
    norm_num at h
    rw [h,z14,z13]
    ring1
  have z16 : spherical_zonal_term 20 16 x =
      557056*x^16/13485 - 278528*x^14/2697 + 6336512*x^12/62031 - 3168256*x^10/62031 + 282880*x^8/20677 - 198016*x^6/103385 + 49504*x^4/392863 - 3536*x^2/1178589 + 13/1178589 := by
    have h := recZ x 14
    norm_num at h
    rw [h,z15,z14]
    ring1
  rw [spherical_zonal_series_eq_sum_term]
  norm_num [sum_range_succ,coef,z0,z2,z3,z4,z6,z8,z10,z12,z16,squareRoot]
  ring1

end DesignFloor

open DesignFloor

theorem op4040_negative_cubic_above_fisher :
    ∃ f : ℕ → ℝ, f 0 = 1 ∧ f 3 < 0 ∧
      (∀ k : ℕ, 12 < k → k ≤ 16 → f k ≤ 0) ∧
      (∀ x : ℝ, |x| ≤ 1 → 0 ≤ spherical_zonal_series 20 16 f x) ∧
      (spherical_design_fisher_number 20 12 : ℝ) < spherical_zonal_series 20 16 f 1 := by
  refine ⟨coef,by simp [coef],by norm_num [coef],?_,?_,?_⟩
  · intro k lo hi
    interval_cases k <;> norm_num [coef]
  · intro x hx
    have a : 0 ≤ 1-x := sub_nonneg.mpr ((le_abs_self x).trans hx)
    have b : 0 ≤ 11-8*x^2 := by
      obtain ⟨l,r⟩ := abs_le.mp hx
      nlinarith [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr l)]
    apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 134089 by norm_num)
    rw [expansion]
    positivity
  have h : spherical_design_fisher_number 20 12 = 219604 := by
    unfold spherical_design_fisher_number
    decide +kernel
  rw [h]
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 134089 by norm_num)
  rw [expansion]
  norm_num [squareRoot]
