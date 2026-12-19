import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.IsSphericalMomentDesign
import AFTD.Kb.Tcs.ConstantDistancePotentialLinearProgrammingBound
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalTerm

/-!
# constant_distance_potentials_delsarte_bound_of_nonpos_coeffs

Topic: combinatorics   Node: a576a7fa3e70

Provenance: original. Related work: arXiv:2612.17520

Let d,p,m,N be natural numbers with d ≥ 2, m ≥ p ≥ 2 and N > 0. For unit directions v_i in real d-space and positive radii r_i indexed by Fin N, suppose the sum over i of ‖u - r_i v_i‖^(2p) is constant for all unit vectors u. Let f be a real sequence with f 0 = 1, f k ≤ 0 for 1 ≤ k ≤ p, and f k ≤ 0 for p < k ≤ m, and let F = spherical_zonal_series d m f be nonnegative on [-1, 1]. Then F(1) ≤ N, and F(1) = N holds only if all radii r_i are equal and the vectors v_i form a spherical p-design.
-/

/-- The Delsarte design bound for constant distance potentials when all nonconstant coefficients are nonpositive (OP-4040 partial). -/
theorem constant_distance_potentials_delsarte_bound_of_nonpos_coeffs
    (d p m N : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p) (hm : p ≤ m) (hN : 0 < N)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1)
    (r : Fin N → ℝ) (hr : ∀ i, 0 < r i)
    (hc : ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, ‖u - r i • v i‖ ^ (2*p)) = C)
    (f : ℕ → ℝ) (hf : f 0 = 1)
    (hlow : ∀ k : ℕ, 1 ≤ k → k ≤ p → f k ≤ 0)
    (htail : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z) :
    spherical_zonal_series d m f 1 ≤ (N:ℝ) ∧
    (spherical_zonal_series d m f 1 = (N:ℝ) →
      (∀ i j, r i = r j) ∧ is_spherical_moment_design p v) := by
  let q : ℕ → ℝ := fun k => if k = 0 then 1 else 0
  have hqpos : 0 < q 0 ∧ q 0 ≤ 1 := by simp [q]
  have hqcost : ∀ k : ℕ, 1 ≤ k → k ≤ p →
      max 0 ((1 - ((k:ℝ) / (p:ℝ))^2) * f k) ≤ q k := by
    intro k hk1 hkp
    have hk0 : k ≠ 0 := by omega
    have hqk : q k = 0 := by simp [q, hk0]
    have hpk : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hkr0 : (0:ℝ) ≤ (k:ℝ) := by positivity
    have hkratio0 : (0:ℝ) ≤ (k:ℝ) / (p:ℝ) := div_nonneg hkr0 (le_of_lt hpk)
    have hkratio1 : (k:ℝ) / (p:ℝ) ≤ 1 := by
      rw [div_le_one hpk]
      exact_mod_cast hkp
    have hsq : ((k:ℝ) / (p:ℝ))^2 ≤ 1 := by
      nlinarith [mul_nonneg hkratio0 (sub_nonneg.mpr hkratio1)]
    have hfac : 0 ≤ 1 - ((k:ℝ) / (p:ℝ))^2 := by linarith
    have hprod : (1 - ((k:ℝ) / (p:ℝ))^2) * f k ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hfac (hlow k hk1 hkp)
    rw [hqk]
    exact max_le le_rfl hprod
  have hQ : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d p q z := by
    intro z hz
    rw [spherical_zonal_series_eq_sum_term]
    have hsum : ∑ k ∈ Finset.range (p + 1), q k * spherical_zonal_term d k z = 1 := by
      rw [Finset.sum_eq_single 0]
      · have h0 : spherical_zonal_term d 0 z = 1 :=
          congrFun (spherical_zonal_term_one d 0 hd).2 z
        simp [q, h0]
      · intro k hk hk0
        simp [q, hk0]
      · intro h0
        exfalso
        apply h0
        simp
    rw [hsum]
    norm_num
  exact (constant_distance_potential_linear_programming_bound
    d p m N hd hp hm hN v hv r hr hc f q hf hqpos htail hqcost hF hQ).2
