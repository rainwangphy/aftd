import AFTD.Prelude
import AFTD.Kb.Tcs.EvenCycleShortcutEnergy

/-!
# even_cycle_shortcut_rayleigh_max

Topic: graphs   Node: dd08bbc7b91c

Provenance: formalization of a published result. Source: scout/2612-13631-asymptotically-optimal-edge-placement-for-algebraic-connect.md

The supremum of the quadratic energy form over all real vectors y on Fin (2k) satisfying sum y = 0 and sum y² = 1.
-/

/-- Maximum of the quadratic energy form over sum-zero unit vectors on 2k endpoints. -/
noncomputable def even_cycle_shortcut_rayleigh_max (k : ℕ) (g : ℕ) (h : Fin (2 * k) → ℤ) : ℝ := sSup { even_cycle_shortcut_energy k g h y | (y : Fin (2 * k) → ℝ) (_ : ∑ j, y j = 0) (_ : ∑ j, (y j)^2 = 1) }
