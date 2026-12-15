import AFTD.Prelude

/-!
# radial_tau_ratio_bounds

Topic: combinatorics   Node: b4354d521dbb

Provenance: formalization of a published result. Source: arXiv:2612.17520 Lemma 2.1 (Constant distance potentials, cross-polytopes and tight spherical 5-designs)

For real numbers r > s > 0, the ratio tau(r) / tau(s) of the radial function tau(t) = (t + 1/t)/2 strictly lies between s/r and r/s.
-/

/-- Radial function ratio bounds between s/r and r/s for unequal positive radii. -/
theorem radial_tau_ratio_bounds {r s : ℝ} (hs : 0 < s) (hsr : s < r) :
    let tau := fun t : ℝ => (t + t⁻¹) / 2
    s / r < tau r / tau s ∧ tau r / tau s < r / s := by
  intro tau
  have hr : 0 < r := hs.trans hsr
  have htau_s : 0 < tau s := by
    dsimp [tau]
    positivity
  have hsq : s * s < r * r := by nlinarith
  constructor
  · rw [div_lt_div_iff₀ hr htau_s]
    dsimp [tau]
    have hs_inv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    have hr_inv : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
    linarith
  · rw [div_lt_div_iff₀ htau_s hs]
    dsimp [tau]
    have h_div : s / r < r / s := by
      rw [div_lt_div_iff₀ hr hs]
      exact hsq
    have h_eq1 : (r + r⁻¹) / 2 * s = (r * s + s / r) / 2 := by
      rw [div_eq_mul_inv s r]
      ring
    have h_eq2 : r * ((s + s⁻¹) / 2) = (r * s + r / s) / 2 := by
      rw [div_eq_mul_inv r s]
      ring
    rw [h_eq1, h_eq2]
    linarith
