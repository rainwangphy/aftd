import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.Op4040OddOrderLift
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.Op4040OptimizerLowBand
import AFTD.Kb.Tcs.Op4040ZonalLowering
import AFTD.Kb.Tcs.Op4040FirstTwoSigns
import AFTD.Kb.Tcs.SphericalDesignLpUpperCoefficients
import AFTD.Kb.Tcs.ConstantDistancePotentialsNonnegativeLowDesignBound
import AFTD.Kb.Tcs.ConstantDistancePotentialsOddEvenModeDesignBound
import AFTD.Kb.Tcs.IsSphericalMomentDesign

/-!
# op4040_interior_sign_reduction

Topic: combinatorics   Node: 779b10193493

Provenance: helper lemma. OP-4040, IN-2720. Ordinary spherical design linear program as in arXiv:2612.00830, for the unrestricted radial question extending arXiv:2612.17520. See the spherical case of the conjecture before (16) in https://doi.org/10.22405/2226-8383-2024-25-4-53-73.

In dimension d≥2 and strength p≥2, suppose there is a finite optimal spherical design polynomial of cutoff n≥p over the unrestricted program with nonnegative coefficients at degrees 3 through p−2, restricted to the even degrees there when p is odd. Then any positive number N of unit directions with positive radii whose sum of 2p-th powers of distances is constant on the unit sphere satisfies the endpoint bound for every finite admissible test of any cutoff m, with equality forcing equal radii and a spherical moment design of strength p.
-/

set_option maxHeartbeats 1800000

theorem op4040_interior_sign_reduction (d p : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p)
    (n : ℕ) (hn : p ≤ n) (g : ℕ → ℝ) (hg : g 0=1)
    (gt : ∀ k : ℕ, p < k → k ≤ n → g k ≤ 0)
    (gF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d n g z)
    (best : IsGreatest (spherical_design_lp_values d p) (spherical_zonal_series d n g 1))
    (hint : ∀ k : ℕ, 3 ≤ k → k+2 ≤ p → (p%2=0 ∨ k%2=0) → 0 ≤ g k)
    (m N : ℕ) (hN : 0 < N)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1)
    (r : Fin N → ℝ) (hr : ∀ i, 0 < r i)
    (hc : ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, ‖u - r i • v i‖ ^ (2*p)) = C)
    (f : ℕ → ℝ) (hf : f 0 = 1)
    (htail : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z) :
    spherical_zonal_series d m f 1 ≤ (N:ℝ) ∧
    (spherical_zonal_series d m f 1 = (N:ℝ) →
      (∀ i j, r i = r j) ∧ is_spherical_moment_design p v) := by
  obtain ⟨a,b⟩ := op4040_first_two_signs d p n hd hp hn g hg gt gF
    (fun q q0 qt qF => best.2 ⟨n,q,q0,qt,qF,rfl⟩)
  have c := (spherical_design_lp_upper_coefficients d p n hd hp hn g hg gt gF best).2.1
  have mid (k : ℕ) (hk : 1 ≤ k) (kp : k < p) (par : p%2=0 ∨ k%2=0) : 0 ≤ g k := by
    rcases (show k=1 ∨ k=2 ∨ k=p-1 ∨ (3≤k ∧ k+2≤p) by omega) with h|h|h|h
    · rwa [h]
    · rwa [h]
    · rwa [h]
    exact hint k h.1 h.2 par
  have win : spherical_zonal_series d m f 1 ≤ spherical_zonal_series d n g 1 :=
    best.2 ⟨m,f,hf,htail,hF,rfl⟩
  have conclusion : spherical_zonal_series d n g 1 ≤ (N:ℝ) ∧
      (spherical_zonal_series d n g 1 = (N:ℝ) →
       (∀ i j, r i = r j) ∧ is_spherical_moment_design p v) := by
    by_cases h : p%2=0
    · exact constant_distance_potentials_nonnegative_low_design_bound d p n N hd hp hn hN
        v hv r hr hc g hg (fun k hk kp => mid k hk kp (.inl h)) gt gF
    exact constant_distance_potentials_odd_even_mode_design_bound d p n N hd hp (by omega) hn hN
      v hv r hr hc g hg (fun k hk kp h => mid k hk kp (.inr h)) (fun k hk km _ => gt k hk km) gF
  exact ⟨win.trans conclusion.1,fun eq => conclusion.2 (conclusion.1.antisymm (eq.ge.trans win))⟩
