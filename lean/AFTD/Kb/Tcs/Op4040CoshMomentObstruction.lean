import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.Op4040ReflectedShiftObstruction

/-!
# op4040_cosh_moment_obstruction

Topic: combinatorics   Node: ed65c67aea49

Provenance: helper lemma. OP-4040, IN-2827. Obstruction to the exact hyperbolic cosine moment construction considered in IN-2547 for constant_distance_potentials_full_delsarte_design_bound, related to the paired terms of arXiv:2612.17520. Experiments 73075, 80088 and 80093. This concerns the proposed construction with exact low moments only.

In dimension 20 with p=4 and h=4 log(3/2)>0, there is no sequence M whose mass M₀ is at most cosh h, whose moments Mₖ equal cosh((1−k/4)h) for k=1,2,3, and whose linear pairing with the coefficients of every zonal polynomial of degree at most three nonnegative on [−1,1] is nonnegative.
-/

set_option maxHeartbeats 1200000

namespace DesignCosh

def test : ℕ → ℝ
  | 0 => 77
  | 1 => -305
  | 2 => 418
  | _ => -190

lemma positive (z : ℝ) (hz : |z| ≤ 1) :
    0 ≤ spherical_zonal_series 20 3 test z := by
  have eq : spherical_zonal_series 20 3 test z = 55 * (1-z) * (2*z-1)^2 := by
    obtain ⟨h1,h2,h3⟩ := ZonalShift.firstThree 20 (by decide) z
    norm_num [spherical_zonal_series_eq_sum_term,Finset.sum_range_succ,test,
      (spherical_zonal_term_one 20 0 (by decide)).2,h1] at h2 h3 ⊢
    linear_combination 22*h2 - 10*h3
  rw [eq]
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (abs_le.mp hz).2)) (sq_nonneg _)

lemma value (n : ℕ) :
    Real.cosh ((n:ℝ) * Real.log (3/2)) = ((3/2:ℝ)^n + ((3/2:ℝ)^n)⁻¹)/2 := by
  rw [Real.cosh_eq,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num)]

end DesignCosh

theorem op4040_cosh_moment_obstruction :
    let h : ℝ := 4 * Real.log (3/2)
    0 < h ∧ ¬ ∃ M : ℕ → ℝ, M 0 ≤ Real.cosh h ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 3 → M k = Real.cosh ((1-(k:ℝ)/4)*h)) ∧
      ∀ f : ℕ → ℝ, (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series 20 3 f z) →
        0 ≤ ∑ k ∈ Finset.range 4, f k * M k := by
  intro h
  refine ⟨mul_pos (by norm_num) (Real.log_pos (by norm_num)),?_⟩
  rintro ⟨M,m0,m,pos⟩
  have m1 := m 1 (by decide) (by decide)
  have m2 := m 2 (by decide) (by decide)
  have m3 := m 3 (by decide) (by decide)
  have check := pos DesignCosh.test DesignCosh.positive
  rw [show h = ((4:ℕ):ℝ) * Real.log (3/2) by unfold h; push_cast; ring,
    DesignCosh.value] at m0
  rw [show (1-((1:ℕ):ℝ)/4)*h = ((3:ℕ):ℝ) * Real.log (3/2) by unfold h; push_cast; ring,
    DesignCosh.value] at m1
  rw [show (1-((2:ℕ):ℝ)/4)*h = ((2:ℕ):ℝ) * Real.log (3/2) by unfold h; push_cast; ring,
    DesignCosh.value] at m2
  rw [show (1-((3:ℕ):ℝ)/4)*h = ((1:ℕ):ℝ) * Real.log (3/2) by unfold h; push_cast; ring,
    DesignCosh.value] at m3
  norm_num [Finset.sum_range_succ,DesignCosh.test] at m0 m1 m2 m3 check
  linarith only [m0,m1,m2,m3,check]
