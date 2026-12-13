import AFTD.Prelude
import AFTD.Kb.Tcs.CycleGapEnergy

/-!
# cycle_gap_rayleigh_max

Topic: graphs   Node: 8a101c3cfe54

Provenance: formalization of a published result. Source: arXiv:2612.13631, OP-3534

Given k : ℕ, g : Fin (2 * k), and h : Fin (2 * k) → ℤ, cycle_gap_rayleigh_max k g h is the supremum over all y : Fin (2 * k) → ℝ satisfying ∑ j, y j = 0 and ∑ j, (y j)^2 = 1 of cycle_gap_energy k g h y.
-/

/-- Maximum Rayleigh energy of gap adjustments over the mean-zero unit sphere. -/
noncomputable def cycle_gap_rayleigh_max (k : ℕ) (g : Fin (2 * k)) (h : Fin (2 * k) → ℤ) : ℝ := sSup { cycle_gap_energy k g h y | (y : Fin (2 * k) → ℝ) (_ : ∑ j, y j = 0) (_ : ∑ j, (y j)^2 = 1) }
