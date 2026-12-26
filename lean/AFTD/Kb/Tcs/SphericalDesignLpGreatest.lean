import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalDesignLpFiniteAttainment
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalTerm

/-!
# spherical_design_lp_greatest

Topic: combinatorics   Node: 2fb1daafe39e

Provenance: helper lemma. OP-4040, IN-2720. Deduce the polynomial-only statement for arXiv:2612.00830 from spherical_design_lp_finite_attainment. This allows use of spherical_design_lp_contact_iff without an existence hypothesis.

For all natural strengths p and integer dimensions d at least three there is an optimizer of degree at most some m at least p, with constant coefficient one, nonpositive coefficients above p through m, and nonnegative values on the closed interval from minus one to one. It attains the largest value at one in the design program over all finite cutoffs.
-/

theorem spherical_design_lp_greatest (d p : ℕ) (hd : 3 ≤ d) :
    ∃ (m : ℕ) (g : ℕ → ℝ), p ≤ m ∧ g 0=1 ∧
      (∀ k, p < k → k ≤ m → g k ≤ 0) ∧
      (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m g z) ∧
      IsGreatest (spherical_design_lp_values d p) (spherical_zonal_series d m g 1) := by
  have two : 2 ≤ d := by omega
  obtain ⟨m, g, hpm, hg0, hgnp, hgnonneg, hmain⟩ :=
    spherical_design_lp_finite_attainment d p hd
  refine ⟨m, g, hpm, hg0, hgnp, hgnonneg, ?_⟩
  constructor
  · exact ⟨m, g, hg0, hgnp, hgnonneg, rfl⟩
  · intro y hy
    rcases hy with ⟨n, f, hf0, hfnp, hfnneg, hfy⟩
    let F : ℕ → ℝ := fun k => if k ≤ n then f k else 0
    have hFzero : ∀ k ∉ Finset.range (n + 1), F k = 0 := by
      intro k hk
      have hkn : ¬ k ≤ n := by
        intro hle
        exact hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      change (if k ≤ n then f k else 0) = 0
      rw [if_neg hkn]
    have hFsumm : Summable F := summable_of_ne_finset_zero hFzero
    have hF0 : F 0 = 1 := by
      change (if 0 ≤ n then f 0 else 0) = 1
      simp [hf0]
    have hFnp : ∀ j, p < j → F j ≤ 0 := by
      intro j hj
      change (if j ≤ n then f j else 0) ≤ 0
      split_ifs with hjn
      · exact hfnp j hj hjn
      · exact le_refl 0
    have hseries (z : ℝ) :
        (∑' k, F k * spherical_zonal_term d k z) =
          spherical_zonal_series d n f z := by
      rw [spherical_zonal_series_eq_sum_term]
      rw [tsum_eq_sum (s := Finset.range (n + 1))]
      · apply Finset.sum_congr rfl
        intro k hk
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        change (if k ≤ n then f k else 0) * spherical_zonal_term d k z =
          f k * spherical_zonal_term d k z
        rw [if_pos hkn]
      · intro k hk
        have hkF : F k = 0 := hFzero k hk
        simp [hkF]
    have hFnonneg : ∀ z : ℝ, |z| ≤ 1 →
        0 ≤ ∑' k, F k * spherical_zonal_term d k z := by
      intro z hz
      rw [hseries z]
      exact hfnneg z hz
    have hsum_one : (∑' k, F k) = spherical_zonal_series d n f 1 := by
      have hfun : (fun k : ℕ => F k) =
          (fun k : ℕ => F k * spherical_zonal_term d k 1) := by
        funext k
        rw [(spherical_zonal_term_one d k two).1, mul_one]
      rw [hfun, hseries 1]
    have hbound := (hmain F hFsumm hF0 hFnp hFnonneg).1
    rw [hsum_one] at hbound
    simpa [hfy] using hbound
