import AFTD.Prelude
import AFTD.Kb.Tcs.EvenCycleShortcutRayleighMax

/-!
# even_cycle_shortcut_gap_coeff

Topic: graphs   Node: 78668567e57d

Provenance: formalization of a published result. Source: scout/2612-13631-asymptotically-optimal-edge-placement-for-algebraic-connect.md

For natural numbers k and r, the optimal gap coefficient L_{k,r} is the infimum over odd natural numbers 1 ≤ g ≤ k and integer vectors h : Fin (2 * k) → ℤ summing to (r : ℤ) of even_cycle_shortcut_rayleigh_max k g h.
-/

/-- Optimal gap coefficient L_{k,r} minimizing the Rayleigh maximum over odd g and balanced offsets h. -/
noncomputable def even_cycle_shortcut_gap_coeff (k : ℕ) (r : ℕ) : ℝ := sInf { even_cycle_shortcut_rayleigh_max k g h | (g : ℕ) (_ : Odd g) (_ : 1 ≤ g) (_ : g ≤ k) (h : Fin (2 * k) → ℤ) (_ : ∑ j, h j = (r : ℤ)) }
