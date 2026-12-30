import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelCovers

/-!
# pinwheel_lifetime

Topic: combinatorics   Node: e7c27ff18a4c

Provenance: formalization of a published result. Source: arXiv:2612.45509 Section 2, Definition 2.1

The lifetime of an instance a : Fin m → ℕ is the supremum in WithTop ℕ of all lengths k : ℕ such that pinwheel_covers a k holds.
-/

/-- The lifetime of an instance is the supremum of lengths of windows it can cover. -/
noncomputable def pinwheel_lifetime {m : ℕ} (a : Fin m → ℕ) : ℕ∞ := sSup { (n : ℕ∞) | ∃ k : ℕ, n = (k : ℕ∞) ∧ pinwheel_covers a k }
