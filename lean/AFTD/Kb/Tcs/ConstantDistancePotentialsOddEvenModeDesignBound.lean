import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040OddOrderLift
import AFTD.Kb.Tcs.ConstantDistancePotentialsNonnegativeLowDesignBound
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.IsSphericalMomentDesign

/-!
# constant_distance_potentials_odd_even_mode_design_bound

Topic: combinatorics   Node: 434e44266ae8

Provenance: original. Related work: OP-4040, IN-2560. Parity consequence of constant_distance_potentials_nonnegative_low_design_bound for the question related to arXiv:2612.17520 and arXiv:2612.00830.

For d≥2, odd p≥2, m≥p and N>0, let N unit vectors in real d-space have positive radii. Assume that the sum of the 2p-th powers of the distances to the resulting points is constant on the unit sphere. Let F be a spherical zonal polynomial through degree m of mean one, nonnegative on the closed interval from minus one to one. Assume its even coefficients are nonnegative below p and nonpositive above p. All odd coefficients are unrestricted. Then F(1)≤N, and equality implies a common radius and distinct directions forming a spherical p-design.
-/

set_option maxHeartbeats 1300000

theorem constant_distance_potentials_odd_even_mode_design_bound
    (d p m N : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p) (hodd : p%2=1) (hm : p ≤ m) (hN : 0 < N)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1)
    (r : Fin N → ℝ) (hr : ∀ i, 0 < r i)
    (hc : ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, ‖u - r i • v i‖ ^ (2*p)) = C)
    (f : ℕ → ℝ) (hf : f 0 = 1)
    (hlow : ∀ k : ℕ, 1 ≤ k → k < p → k%2=0 → 0 ≤ f k)
    (htail : ∀ k : ℕ, p < k → k ≤ m → k%2=0 → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z) :
    spherical_zonal_series d m f 1 ≤ (N:ℝ) ∧
    (spherical_zonal_series d m f 1 = (N:ℝ) →
      (∀ i j, r i = r j) ∧ is_spherical_moment_design p v) := by
  obtain ⟨g,h0,gl,gt,gn,le⟩ := op4040_odd_order_lift d p m hd hodd f hf hlow htail hF
  obtain ⟨b,rig⟩ := constant_distance_potentials_nonnegative_low_design_bound d p (m+1) N
    hd hp (by omega) hN v hv r hr hc g h0 gl gt gn
  exact ⟨le.trans b,fun h => rig (b.antisymm (h.ge.trans le))⟩
