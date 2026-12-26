import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.IsSphericalMomentDesign
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.Op4040InteriorSignReduction
import AFTD.Kb.Tcs.SphericalDesignLpUpperStrip

/-!
# op4040_active_block_transfer

Topic: combinatorics   Node: e2f4ab4f6035

Provenance: helper lemma. OP-4040, IN-2720. Consequence of the monic recurrence sign argument for the transfer of the LP of arXiv:2612.00830 to the setting of arXiv:2612.17520.

In dimension d at least four and strength p at least two, assume there is a finite unrestricted optimizer through degree n at least p whose coefficients at every index i of parity p+1 with p+1<i<2p−1−(p mod 2) are present and nonzero. Then the unequal-radius distance potential condition of order 2p implies the ordinary spherical design LP bound for every admissible finite cutoff, and equality forces a common radius and a spherical moment design of strength p.
-/

theorem op4040_active_block_transfer (d p : ℕ) (hd : 4 ≤ d) (hp : 2 ≤ p)
    (n : ℕ) (hn : p ≤ n) (g : ℕ → ℝ) (hg : g 0=1)
    (gt : ∀ k : ℕ, p < k → k ≤ n → g k ≤ 0)
    (gF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d n g z)
    (best : IsGreatest (spherical_design_lp_values d p) (spherical_zonal_series d n g 1))
    (active : ∀ i : ℕ, p+1 < i → i < 2*p-1-(p%2) → i%2=(p+1)%2 → i ≤ n ∧ g i ≠ 0)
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

  refine op4040_interior_sign_reduction d p (by omega) hp n hn g hg gt gF best ?_
    m N hN v hv r hr hc f hf htail hF
  intro k hk hk' parity
  have sign := spherical_design_lp_upper_strip d p n (p+1-k) hd hp hn (by omega) (by omega)
    g hg gt gF best (fun i il ih im => active i il (by omega) im)
  rwa [show p+1-(p+1-k)=k by omega] at sign
