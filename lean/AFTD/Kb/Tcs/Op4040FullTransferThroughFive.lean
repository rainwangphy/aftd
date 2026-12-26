import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040InteriorSignReduction
import AFTD.Kb.Tcs.SphericalDesignLpGreatest
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.IsSphericalMomentDesign
import AFTD.Kb.Tcs.SphericalDesignLpValues

/-!
# op4040_full_transfer_through_five

Topic: combinatorics   Node: f06120a1f035

Provenance: helper lemma. IN-2720, OP-4040. Test the unrestricted optimizer route on the first strengths with no interior signs to check, following arXiv:2612.17520.

For d at least three and p from two through five, constant sums on the unit sphere of the 2p-th powers of distances to N positive-radius sources imply every ordinary spherical design linear programming bound of strength p and any finite cutoff, with equality forcing a common radius and a spherical moment design.
-/

theorem op4040_full_transfer_through_five (d p : ℕ) (hd : 3 ≤ d) (hp : 2 ≤ p) (hp5 : p ≤ 5)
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

  obtain ⟨n,g,hn,hg,gt,gF,best⟩ := spherical_design_lp_greatest d p hd
  refine op4040_interior_sign_reduction d p (by omega) hp n hn g hg gt gF best ?_
    m N hN v hv r hr hc f hf htail hF
  intro k hk hk' parity
  omega
