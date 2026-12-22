import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040MixedCertificate
import AFTD.Kb.Tcs.Op4040RadialCertificateBound
import AFTD.Kb.Tcs.ConstantDistancePotentialsDelsarteBoundOfEqualRadii
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.IsSphericalMomentDesign
import AFTD.Kb.Tcs.DistanceRadialZonalCertificate

/-!
# constant_distance_potentials_nonnegative_low_design_bound

Topic: combinatorics   Node: 7ecbf861aaec

Provenance: original. Related work: OP-4040, IN-2560. The source arXiv:2612.17520 treats sixth and tenth powers. The ordinary design program in arXiv:2612.00830 allows arbitrary low coefficients. The earlier unequal-radius bound constant_distance_potential_linear_programming_bound requires a second polynomial. This partial transfer assumes nonnegative coefficients only in degrees 1 to p−1 and needs no second polynomial.

Let d,p,m,N be natural numbers with d≥2, m≥p≥2 and N>0. Suppose v_i are unit vectors in real d-space, r_i are positive radii and the sum over i of the 2p-th powers of the distances from u to r_i v_i is constant on the unit sphere. Let F be the finite spherical zonal series through degree m with real coefficients f, normalized at degree zero by f(0)=1. Assume F is nonnegative on the closed interval from minus one to one, f(k) is nonnegative for 1≤k<p and nonpositive for p<k≤m. There is no sign condition at p. Then F(1)≤N. Equality implies that all radii are equal and that the directions are distinct and form a spherical p-design.
-/

set_option maxHeartbeats 1300000

theorem constant_distance_potentials_nonnegative_low_design_bound
    (d p m N : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p) (hm : p ≤ m) (hN : 0 < N)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1)
    (r : Fin N → ℝ) (hr : ∀ i, 0 < r i)
    (hc : ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, ‖u - r i • v i‖ ^ (2*p)) = C)
    (f : ℕ → ℝ) (hf : f 0 = 1)
    (hlow : ∀ k : ℕ, 1 ≤ k → k < p → 0 ≤ f k)
    (htail : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z) :
    spherical_zonal_series d m f 1 ≤ (N:ℝ) ∧
    (spherical_zonal_series d m f 1 = (N:ℝ) →
      (∀ i j, r i = r j) ∧ is_spherical_moment_design p v) := by
  obtain ⟨K,hK⟩ := op4040_mixed_certificate hd hp r hr f hf hlow htail hF
  obtain ⟨le,eq⟩ := op4040_radial_certificate_bound hd hm hN v hv r hr hc K _ hK
  exact ⟨le,fun e => ⟨eq e,(constant_distance_potentials_delsarte_bound_of_equal_radii
    d p m N hd hp hm hN v hv r hr (eq e) hc f hf htail hF).2 e⟩⟩
