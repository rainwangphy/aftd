import AFTD.Prelude
import AFTD.Kb.Tcs.DiscFourier

/-!
# discSignClass

Topic: combinatorics   Node: 01d4f39bdfcf

Provenance: formalization of a published result. Source: arXiv:2612.12000 (1.5) -- Discrete sign uncertainty constants and their limits

The class of real even functions f on ZMod (2q+1) satisfying s * f(0) ≤ 0, discFourier q f 0 ≤ 0, 1 ≤ f(q), and 1 ≤ s * discFourier q f q.
-/

/-- The discrete sign uncertainty class of real even functions on ZMod (2q+1) for sign parameter s. -/
def discSignClass (s : ℝ) (q : ℕ) : Set (ZMod (2 * q + 1) → ℝ) := {f | Function.Even f ∧
       s * f 0 ≤ 0 ∧
       discFourier q f 0 ≤ 0 ∧
       1 ≤ f q ∧
       1 ≤ s * discFourier q f q}
