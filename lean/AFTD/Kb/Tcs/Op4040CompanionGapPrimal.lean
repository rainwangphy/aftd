import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.Op4040ZonalLowering

/-!
# op4040_companion_gap_primal

Topic: combinatorics   Node: d6f1e56d36df

Provenance: helper lemma. OP-4040, IN-2827. Ordinary feasible witness for the comparison with the paired constant distance potential bound of OP-3950, motivated by arXiv:2612.17520. Rational factorization from 67150, 80917, 80939, 80943, 80947, 80959.

There is a real coefficient sequence f indexed by natural numbers with f(0)=1, f(k)≥0 for 1≤k<12 and f(k)≤0 for 12<k≤22. Its dimension-six spherical zonal series through degree 22 is nonnegative throughout [−1,1] and takes a value strictly greater than 900 at 1. No sign condition is imposed at k=12 or above 22.
-/

set_option maxHeartbeats 6500000
set_option maxRecDepth 4200
open Finset
namespace DesignGapPrimal

noncomputable def coef : ℕ → ℝ
  | 0 => 1
  | 1 => 1097055 / 214196
  | 2 => 12027665 / 749686
  | 3 => 47949375 / 1499372
  | 4 => 22373055 / 374843
  | 5 => 4419495 / 53549
  | 6 => 44925932 / 374843
  | 7 => 6960546 / 53549
  | 8 => 238646215 / 1499372
  | 9 => 101486671 / 749686
  | 10 => 53325642 / 374843
  | 11 => 60814169 / 749686
  | 12 => 15479221 / 214196
  | 13 => -93705 / 749686
  | 14 => -41548 / 374843
  | 15 => -35556639 / 749686
  | 16 => -38296665 / 1499372
  | 17 => -8401515 / 214196
  | 18 => -1289925 / 107098
  | 19 => -2546775 / 214196
  | _ => 0

noncomputable def squareRoot (x : ℝ) :=
  53760*x^9 + 43776*x^8 - 58880*x^7 - 46592*x^6 + 18336*x^5 +
    13680*x^4 - 1808*x^3 - 1116*x^2 + 40*x + 13

lemma recZ (x : ℝ) (k : ℕ) : spherical_zonal_term 6 (k+2) x =
    ((2*(k:ℝ)+6)*x*spherical_zonal_term 6 (k+1) x -
      (k+1)*spherical_zonal_term 6 k x)/(k+5) := by
  have h := (op4040_zonal_lowering 6 (by decide) (k+1) x).2
  norm_num at h
  apply (eq_div_iff (by positivity)).mpr
  linear_combination h

lemma expansion (x : ℝ) :
    1499372 * spherical_zonal_series 6 22 coef x =
      3*(15-14*x)*(squareRoot x)^2 := by
  have z0 : spherical_zonal_term 6 0 x = 1 :=
    congrFun (spherical_zonal_term_one 6 0 (by decide)).2 x
  have z1 : spherical_zonal_term 6 1 x = x := by
    have h := (op4040_zonal_lowering 6 (by decide) 0 x).2
    norm_num [z0] at h
    linarith
  have z2 : spherical_zonal_term 6 2 x =
      6*x^2/5 - 1/5 := by
    have h := recZ x 0
    norm_num at h
    rw [h,z1,z0]
    ring1
  have z3 : spherical_zonal_term 6 3 x =
      8*x^3/5 - 3*x/5 := by
    have h := recZ x 1
    norm_num at h
    rw [h,z2,z1]
    ring1
  have z4 : spherical_zonal_term 6 4 x =
      16*x^4/7 - 48*x^2/35 + 3/35 := by
    have h := recZ x 2
    norm_num at h
    rw [h,z3,z2]
    ring1
  have z5 : spherical_zonal_term 6 5 x =
      24*x^5/7 - 20*x^3/7 + 3*x/7 := by
    have h := recZ x 3
    norm_num at h
    rw [h,z4,z3]
    ring1
  have z6 : spherical_zonal_term 6 6 x =
      16*x^6/3 - 40*x^4/7 + 10*x^2/7 - 1/21 := by
    have h := recZ x 4
    norm_num at h
    rw [h,z5,z4]
    ring1
  have z7 : spherical_zonal_term 6 7 x =
      128*x^7/15 - 56*x^5/5 + 4*x^3 - x/3 := by
    have h := recZ x 5
    norm_num at h
    rw [h,z6,z5]
    ring1
  have z8 : spherical_zonal_term 6 8 x =
      768*x^8/55 - 3584*x^6/165 + 112*x^4/11 - 16*x^2/11 + 1/33 := by
    have h := recZ x 6
    norm_num at h
    rw [h,z7,z6]
    ring1
  have z9 : spherical_zonal_term 6 9 x =
      256*x^9/11 - 2304*x^7/55 + 1344*x^5/55 - 56*x^3/11 + 3*x/11 := by
    have h := recZ x 7
    norm_num at h
    rw [h,z8,z7]
    ring1
  have z10 : spherical_zonal_term 6 10 x =
      512*x^10/13 - 11520*x^8/143 + 8064*x^6/143 - 2240*x^4/143 + 210*x^2/143 - 3/143 := by
    have h := recZ x 8
    norm_num at h
    rw [h,z9,z8]
    ring1
  have z11 : spherical_zonal_term 6 11 x =
      6144*x^11/91 - 14080*x^9/91 + 11520*x^7/91 - 576*x^5/13 + 80*x^3/13 - 3*x/13 := by
    have h := recZ x 9
    norm_num at h
    rw [h,z10,z9]
    ring1
  have z12 : spherical_zonal_term 6 12 x =
      4096*x^12/35 - 135168*x^10/455 + 25344*x^8/91 - 1536*x^6/13 + 288*x^4/13 - 96*x^2/65 + 1/65 := by
    have h := recZ x 10
    norm_num at h
    rw [h,z11,z10]
    ring1
  have z13 : spherical_zonal_term 6 13 x =
      1024*x^13/5 - 19968*x^11/35 + 4224*x^9/7 - 2112*x^7/7 + 72*x^5 - 36*x^3/5 + x/5 := by
    have h := recZ x 11
    norm_num at h
    rw [h,z12,z11]
    ring1
  have z14 : spherical_zonal_term 6 14 x =
      6144*x^14/17 - 93184*x^12/85 + 109824*x^10/85 - 12672*x^8/17 + 3696*x^6/17 - 504*x^4/17 + 126*x^2/85 - 1/85 := by
    have h := recZ x 12
    norm_num at h
    rw [h,z13,z12]
    ring1
  have z15 : spherical_zonal_term 6 15 x =
      32768*x^15/51 - 35840*x^13/17 + 46592*x^11/17 - 91520*x^9/51 + 10560*x^7/17 - 1848*x^5/17 + 140*x^3/17 - 3*x/17 := by
    have h := recZ x 13
    norm_num at h
    rw [h,z14,z13]
    ring1
  have z16 : spherical_zonal_term 6 16 x =
      65536*x^16/57 - 1310720*x^14/323 + 1863680*x^12/323 - 4100096*x^10/969 + 549120*x^8/323 - 118272*x^6/323 + 12320*x^4/323 - 480*x^2/323 + 3/323 := by
    have h := recZ x 14
    norm_num at h
    rw [h,z15,z14]
    ring1
  have z17 : spherical_zonal_term 6 17 x =
      196608*x^17/95 - 2228224*x^15/285 + 229376*x^13/19 - 186368*x^11/19 + 256256*x^9/57 - 109824*x^7/95 + 14784*x^5/95 - 176*x^3/19 + 3*x/19 := by
    have h := recZ x 15
    norm_num at h
    rw [h,z16,z15]
    ring1
  have z18 : spherical_zonal_term 6 18 x =
      131072*x^18/35 - 10027008*x^16/665 + 3342336*x^14/133 - 425984*x^12/19 + 219648*x^10/19 - 329472*x^8/95 + 54912*x^6/95 - 6336*x^4/133 + 198*x^2/133 - 1/133 := by
    have h := recZ x 16
    norm_num at h
    rw [h,z17,z16]
    ring1
  have z19 : spherical_zonal_term 6 19 x =
      524288*x^19/77 - 11206656*x^17/385 + 20054016*x^15/385 - 557056*x^13/11 + 319488*x^11/11 - 9984*x^9 + 9984*x^7/5 - 7488*x^5/35 + 72*x^3/7 - x/7 := by
    have h := recZ x 17
    norm_num at h
    rw [h,z18,z17]
    ring1
  rw [spherical_zonal_series_eq_sum_term]
  norm_num [sum_range_succ,coef,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,
    z12,z13,z14,z15,z16,z17,z18,z19,squareRoot]
  ring1

end DesignGapPrimal

theorem op4040_companion_gap_primal :
    ∃ f : ℕ → ℝ, f 0 = 1 ∧
      (∀ k : ℕ, 1 ≤ k → k < 12 → 0 ≤ f k) ∧
      (∀ k : ℕ, 12 < k → k ≤ 22 → f k ≤ 0) ∧
      (∀ x : ℝ, |x| ≤ 1 → 0 ≤ spherical_zonal_series 6 22 f x) ∧
      900 < spherical_zonal_series 6 22 f 1 := by
  refine ⟨DesignGapPrimal.coef,by simp [DesignGapPrimal.coef],?_,?_,?_,?_⟩
  · intro k lo hi
    interval_cases k <;> norm_num [DesignGapPrimal.coef]
  · intro k lo hi
    interval_cases k <;> norm_num [DesignGapPrimal.coef]
  · intro x hx
    have a : 0 ≤ 15-14*x := by linarith [(le_abs_self x).trans hx]
    apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 1499372 by norm_num)
    rw [DesignGapPrimal.expansion]
    positivity
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 1499372 by norm_num)
  rw [DesignGapPrimal.expansion]
  norm_num [DesignGapPrimal.squareRoot]
