import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm

/-!
# spherical_design_lp_dual_bound

Topic: combinatorics   Node: fb947a5598a7

Provenance: helper lemma. Helper for OP-4252. OP-4252, the proposed subthreshold extension of Hexagon 2612.00434v1, Theorem 1. The preprint gives Fisher optimality for d at least n²+2. The proportional-strength regime of arXiv:2612.00830 differs from the transition here.

For d ≥ 2, a finite probability rule on [-1,1] with nonnegative zonal moments at every positive degree and zero moments at degrees one through p bounds every value y in spherical_design_lp_values d p. Its mass at one times y is at most one.
-/

open Finset
set_option maxHeartbeats 1500000

theorem spherical_design_lp_dual_bound (d p : ℕ) (hd : 2 ≤ d)
    {ι : Type} (s : Finset ι) (w z : ι → ℝ)
    (pos : ∀ i ∈ s, 0 ≤ w i ∧ |z i| ≤ 1)
    (mass : ∑ i ∈ s, w i = 1)
    (mom : ∀ k : ℕ, 1 ≤ k →
      let u := ∑ i ∈ s, w i * spherical_zonal_term d k (z i)
      0 ≤ u ∧ (k ≤ p → u = 0))
    (y : ℝ) (hy : y ∈ spherical_design_lp_values d p) :
    (∑ i ∈ s, if z i = 1 then w i else 0) * y ≤ 1 := by
  classical
  obtain ⟨m,f,hf,ht,hF,rfl⟩ := hy
  let F := spherical_zonal_series d m f
  let U (k : ℕ) := ∑ i ∈ s, w i * spherical_zonal_term d k (z i)
  have e : (∑ i ∈ s, w i * F (z i)) = ∑ k ∈ range (m+1), f k * U k := by
    simp only [F,U,spherical_zonal_series_eq_sum_term,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
  calc
    _ ≤ ∑ i ∈ s, w i * F (z i) := by
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      split
      · rename_i h
        rw [h]
      · rw [zero_mul]
        exact mul_nonneg (pos i hi).1 (hF (z i) (pos i hi).2)
    _ ≤ 1 := by
      rw [e,sum_range_succ',hf,show U 0 = 1 from by
        simpa [U,(spherical_zonal_term_one d 0 hd).2] using mass,one_mul]
      apply add_le_of_nonpos_left
      apply sum_nonpos
      intro k hk
      by_cases h : k+1 ≤ p
      · rw [show U (k+1) = 0 from (mom _ (by omega)).2 h,mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg
          (ht _ (by omega) (Nat.succ_le_of_lt (mem_range.mp hk))) (mom _ (by omega)).1
