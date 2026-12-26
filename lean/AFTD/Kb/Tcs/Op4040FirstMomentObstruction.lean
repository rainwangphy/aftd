import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.Op4040ZonalLowering

/-!
# op4040_first_moment_obstruction

Topic: combinatorics   Node: 950ffc9995b8

Provenance: original. Related work: OP-4040, IN-2827, following experiment 73883 in IN-2573. A counterexample to replacing the cube in op4040_optimizer_first_lower by the first power in the ordinary spherical design program of arXiv:2612.00830. The proposed strengthening arose during the unequal-radius transfer for arXiv:2612.17520. The five-node quadrature and the value 240 are classical in the tight seven-design setting. Experiments 79997, 80001 and 80005 recover an exact optimizer from the contact equations.

There exists a function f from the natural numbers to the reals such that f(0)=1, f(k)≤0 for each 7<k≤11 and the spherical zonal series of f in dimension 8 through degree 11 is nonnegative on [−1,1]. For every function g with those same three properties, the series of g at 1 is at most the series of f at 1, both at dimension 8 and cutoff 11. The series of f at 1 is 240, and f(1)/8=185/384 and f(1)/8<7/(7+8−1), where f(1) is the first coefficient. Neither sequence has any restriction at indices beyond 11.
-/

set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

namespace DesignFirstMoment

lemma expand (f : ℕ → ℝ) (t : ℝ) :
    spherical_zonal_series 8 11 f t =
    f 0 + f 1*t +
    f 2*((8*t^2-1)/7) +
    f 3*(t*(10*t^2-3)/7) +
    f 4*((40*t^4-20*t^2+1)/21) +
    f 5*(t*(56*t^4-40*t^2+5)/21) +
    f 6*((896*t^6-840*t^4+180*t^2-5)/231) +
    f 7*(t*(192*t^6-224*t^4+70*t^2-5)/33) +
    f 8*((3840*t^8-5376*t^6+2240*t^4-280*t^2+5)/429) +
    f 9*(t*(14080*t^8-23040*t^6+12096*t^4-2240*t^2+105)/1001) +
    f 10*((22528*t^10-42240*t^8+26880*t^6-6720*t^4+560*t^2-7)/1001) +
    f 11*(t*(3328*t^10-7040*t^8+5280*t^6-1680*t^4+210*t^2-7)/91) := by
  have step (n : ℕ) := (op4040_zonal_lowering 8 (by decide) n t).2
  have h0 : spherical_zonal_term 8 0 t = 1 :=
    congrFun (spherical_zonal_term_one 8 0 (by decide)).2 t
  have h1 : spherical_zonal_term 8 1 t = t := by
    have a := step 0
    norm_num [h0] at a
    linarith
  have h2 : spherical_zonal_term 8 2 t = (8*t^2-1)/7 := by
    have a := step 1
    norm_num [h0,h1] at a
    linear_combination a/7
  have h3 : spherical_zonal_term 8 3 t = t*(10*t^2-3)/7 := by
    have a := step 2
    norm_num [h1,h2] at a
    linear_combination a/8
  have h4 : spherical_zonal_term 8 4 t = (40*t^4-20*t^2+1)/21 := by
    have a := step 3
    norm_num [h2,h3] at a
    linear_combination a/9
  have h5 : spherical_zonal_term 8 5 t = t*(56*t^4-40*t^2+5)/21 := by
    have a := step 4
    norm_num [h3,h4] at a
    linear_combination a/10
  have h6 : spherical_zonal_term 8 6 t = (896*t^6-840*t^4+180*t^2-5)/231 := by
    have a := step 5
    norm_num [h4,h5] at a
    linear_combination a/11
  have h7 : spherical_zonal_term 8 7 t = t*(192*t^6-224*t^4+70*t^2-5)/33 := by
    have a := step 6
    norm_num [h5,h6] at a
    linear_combination a/12
  have h8 : spherical_zonal_term 8 8 t =
      (3840*t^8-5376*t^6+2240*t^4-280*t^2+5)/429 := by
    have a := step 7
    norm_num [h6,h7] at a
    linear_combination a/13
  have h9 : spherical_zonal_term 8 9 t =
      t*(14080*t^8-23040*t^6+12096*t^4-2240*t^2+105)/1001 := by
    have a := step 8
    norm_num [h7,h8] at a
    linear_combination a/14
  have h10 : spherical_zonal_term 8 10 t =
      (22528*t^10-42240*t^8+26880*t^6-6720*t^4+560*t^2-7)/1001 := by
    have a := step 9
    norm_num [h8,h9] at a
    linear_combination a/15
  have h11 : spherical_zonal_term 8 11 t =
      t*(3328*t^10-7040*t^8+5280*t^6-1680*t^4+210*t^2-7)/91 := by
    have a := step 10
    norm_num [h9,h10] at a
    linear_combination a/16
  rw [spherical_zonal_series_eq_sum_term]
  norm_num [Finset.sum_range_succ,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]

-- The five nodes integrate all positive degrees through eleven except degree eight.
lemma rule (f : ℕ → ℝ) :
    spherical_zonal_series 8 11 f 1 + spherical_zonal_series 8 11 f (-1) +
      56 * (spherical_zonal_series 8 11 f (1/2) + spherical_zonal_series 8 11 f (-1/2)) +
      126 * spherical_zonal_series 8 11 f 0 = 240 * (f 0 + 3/143 * f 8) := by
  norm_num [expand]
  ring

noncomputable def coeff : ℕ → ℝ
  | 0 => 1
  | 1 => 185/48
  | 2 => 335/18
  | 3 => 1715/64
  | 4 => 182/3
  | 5 => 2695/48
  | 6 => 65
  | 7 => 8195/192
  | 10 => -455/18
  | 11 => -455/48
  | _ => 0

lemma factor (t : ℝ) :
    spherical_zonal_series 8 11 coeff t =
      5/9 * t^4 * (t+1) * (4*t^2-1)^2 * (88-25*t-39*t^2) := by
  rw [expand]
  norm_num [coeff]
  ring

lemma positive (t : ℝ) (ht : |t| ≤ 1) :
    0 ≤ spherical_zonal_series 8 11 coeff t := by
  obtain ⟨l,h⟩ := abs_le.mp ht
  have ht1 : 0 ≤ t+1 := by linarith
  have ht2 : 0 ≤ 88-25*t-39*t^2 := by nlinarith
  rw [factor]
  positivity

lemma bound (g : ℕ → ℝ) (g0 : g 0 = 1) (g8 : g 8 ≤ 0)
    (hg : ∀ t : ℝ, |t| ≤ 1 → 0 ≤ spherical_zonal_series 8 11 g t) :
    spherical_zonal_series 8 11 g 1 ≤ 240 := by
  linarith only [rule g, g0, g8, hg (-1) (by norm_num), hg (1/2) (by norm_num),
    hg (-1/2) (by norm_num), hg 0 (by norm_num)]

end DesignFirstMoment

open DesignFirstMoment

theorem op4040_first_moment_obstruction :
    ∃ f : ℕ → ℝ, f 0 = 1 ∧
      (∀ k : ℕ, 7 < k → k ≤ 11 → f k ≤ 0) ∧
      (∀ t : ℝ, |t| ≤ 1 → 0 ≤ spherical_zonal_series 8 11 f t) ∧
      (∀ g : ℕ → ℝ, g 0 = 1 → (∀ k : ℕ, 7 < k → k ≤ 11 → g k ≤ 0) →
        (∀ t : ℝ, |t| ≤ 1 → 0 ≤ spherical_zonal_series 8 11 g t) →
        spherical_zonal_series 8 11 g 1 ≤ spherical_zonal_series 8 11 f 1) ∧
      spherical_zonal_series 8 11 f 1 = 240 ∧
      f 1 / 8 = 185/384 ∧ f 1 / 8 < 7/(7+8-1) := by
  have top : spherical_zonal_series 8 11 coeff 1 = 240 := by norm_num [factor]
  refine ⟨coeff,by norm_num [coeff],?_,positive,?_,top,by norm_num [coeff],by norm_num [coeff]⟩
  · intro k l h
    interval_cases k <;> norm_num [coeff]
  intro g g0 gt hg
  rw [top]
  exact bound g g0 (gt 8 (by decide) (by decide)) hg
