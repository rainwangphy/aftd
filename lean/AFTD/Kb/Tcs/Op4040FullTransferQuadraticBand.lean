import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalDesignLpTwoModeEventually
import AFTD.Kb.Tcs.ConstantDistancePotentialsNonnegativeLowDesignBound
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.IsSphericalMomentDesign

/-!
# op4040_full_transfer_quadratic_band

Topic: combinatorics   Node: 77d8ac9bde3f

Provenance: original. Related work: OP-4040, IN-2586. Unequal-radius design bound suggested by arXiv:2612.17520. Use the existence of the unrestricted ordinary optimizer proved in spherical_design_lp_two_mode_eventually for OP-4252 and the mixed radial certificate of constant_distance_potentials_nonnegative_low_design_bound. In this range the universal optimizer sign question can be bypassed.

For all sufficiently large natural numbers n, every dimension d at least two with n squared at most twice d and d at most n squared minus two has the following property. Given a positive number N of unit directions v_i in real d-space with positive radii r_i, suppose the sum of the powers of exponent 4n of the distances from r_i v_i to any unit vector is independent of that vector. For every natural cutoff m at least 2n and every zonal polynomial F through m in dimension d, nonnegative on the closed interval from minus one to one with constant coefficient one and nonpositive coefficients above 2n, N is at least F(1). Equality implies that all the radii are equal and the directions form a spherical moment design of strength 2n.
-/

theorem op4040_full_transfer_quadratic_band :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ d : ℕ, 2 ≤ d → n^2 ≤ 2*d → d ≤ n^2-2 →
      ∀ m N : ℕ, 2*n ≤ m → 0 < N →
      ∀ v : Fin N → EuclideanSpace ℝ (Fin d), (∀ i, ‖v i‖ = 1) →
      ∀ r : Fin N → ℝ, (∀ i, 0 < r i) →
      (∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
        (∑ i, ‖u - r i • v i‖ ^ (2*(2*n))) = C) →
      ∀ f : ℕ → ℝ, f 0 = 1 → (∀ k : ℕ, 2*n < k → k ≤ m → f k ≤ 0) →
        (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z) →
        spherical_zonal_series d m f 1 ≤ (N:ℝ) ∧
        (spherical_zonal_series d m f 1 = (N:ℝ) →
          (∀ i j, r i = r j) ∧ is_spherical_moment_design (2*n) v) := by
  filter_upwards [spherical_design_lp_two_mode_eventually, Filter.eventually_ge_atTop 1] with n hopt hn
  intro d hd hnd1 hnd2 m N hm hN v hv r hr hc f hf0 hftail hfz
  obtain ⟨g, g0, glow, ge1, ge2, gs3, gs4, gpos, gwin⟩ := hopt d hnd1 hnd2
  have hf_in : spherical_zonal_series d m f 1 ∈ spherical_design_lp_values d (2*n) :=
    ⟨m, f, hf0, hftail, hfz, rfl⟩
  have hf_le_g : spherical_zonal_series d m f 1 ≤ spherical_zonal_series d (2*n+4) g 1 :=
    gwin.2 hf_in
  have hg_bound :
      spherical_zonal_series d (2*n+4) g 1 ≤ (N:ℝ) ∧
      (spherical_zonal_series d (2*n+4) g 1 = (N:ℝ) →
        (∀ i j, r i = r j) ∧ is_spherical_moment_design (2*n) v) := by
    apply constant_distance_potentials_nonnegative_low_design_bound d (2*n) (2*n+4) N hd
      (by omega) (by omega) hN v hv r hr hc g g0
    · intro k hk1 hk2
      exact glow k hk1 (by omega)
    · intro k hk1 hk2
      rcases (show k = 2*n+1 ∨ k = 2*n+2 ∨ k = 2*n+3 ∨ k = 2*n+4 by omega) with
        rfl | rfl | rfl | rfl
      · exact ge1.le
      · exact ge2.le
      · exact gs3.le
      · exact gs4.le
    · exact gpos
  refine ⟨hf_le_g.trans hg_bound.1, ?_⟩
  intro heq
  have hg_eq : spherical_zonal_series d (2*n+4) g 1 = (N:ℝ) := by
    linarith [hf_le_g, hg_bound.1]
  exact hg_bound.2 hg_eq
