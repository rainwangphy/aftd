import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040EndpointRule
import AFTD.Kb.Tcs.Op4040EndpointPositive
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.SphericalDesignFisherNumber
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalTerm

/-!
# op4040_endpoint_lp_bound

Topic: combinatorics   Node: 5eb2427090ca

Provenance: helper lemma. OP-4040, IN-2573. Apply op4040_endpoint_positive to op4040_endpoint_rule, and integrate the finite zonal series against the rule. This gives the endpoint comparison needed before applying constant_distance_potential_fisher_rigidity. Design LP as in arXiv:2612.00830.

Let n≥1, d≥1024 n² and m≥2n be integers. If a real zonal series through degree m in dimension d is nonnegative on [−1,1], has constant coefficient one and has nonpositive coefficients in every degree from 2n+1 through m, its value at one is at most spherical_design_fisher_number d (2n).
-/

open Finset

theorem op4040_endpoint_lp_bound (d n m : ℕ) (hn : 1 ≤ n)
    (h : 1024*n^2 ≤ d) (hm : 2*n ≤ m) (f : ℕ → ℝ) (hf : f 0 = 1)
    (ht : ∀ k : ℕ, 2*n < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z) :
    spherical_zonal_series d m f 1 ≤ (spherical_design_fisher_number d (2*n) : ℝ) := by
  classical
  have hd := (DesignEndpoint.large d n h hn).1
  obtain ⟨w,z,b,one,pos,zb,wb,root,mom⟩ := op4040_endpoint_rule d n hd hn
  have wbpos : 0 < w b := pos_of_mul_pos_left (show 0 < w b * (spherical_design_fisher_number d (2*n):ℝ) by rw [wb]; exact one_pos)
    (by exact Nat.cast_nonneg (α := ℝ) (spherical_design_fisher_number d (2*n)))
  apply le_of_mul_le_mul_left _ wbpos
  rw [wb]
  calc
    _ = w b * spherical_zonal_series d m f (z b) := by rw [zb]
    _ ≤ ∑ a, w a * spherical_zonal_series d m f (z a) :=
      single_le_sum (fun a _ => mul_nonneg (pos a).1 (hF _ (pos a).2)) (mem_univ b)
    _ = ∑ k ∈ range (m+1), f k * ∑ a, w a * spherical_zonal_term d k (z a) := by
      simp only [spherical_zonal_series_eq_sum_term,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ 1 := by
      rw [sum_range_succ']
      have t : (∑ k ∈ range m, f (k+1) * ∑ a, w a * spherical_zonal_term d (k+1) (z a)) ≤ 0 := by
        refine sum_nonpos fun k hk => ?_
        have km := mem_range.mp hk
        rcases le_or_gt (k+1) (2*n) with l|r
        · rw [mom _ (by omega) l,mul_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (ht _ r (by omega))
          (op4040_endpoint_positive d n hn h univ w z one (fun a _ => pos a)
            (fun a _ => root a) mom _ r).le
      simpa [hf,(spherical_zonal_term_one d 0 hd).2,one] using add_le_add_left t (1:ℝ)
