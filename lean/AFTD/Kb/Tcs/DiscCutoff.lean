import AFTD.Prelude
import AFTD.Kb.Tcs.DiscFourier

/-!
# discCutoff

Topic: combinatorics   Node: 51b1cd77ae21

Provenance: formalization of a published result. Source: arXiv:2612.12000 (1.6) -- Discrete sign uncertainty constants and their limits

The predicate asserting that a function f on ZMod (2q+1) and s times its discrete Fourier transform are nonnegative at all points with absolute value at least k.
-/

/-- The predicate asserting that f and s * discFourier q f are nonnegative for all elements of ZMod (2q+1) with absolute value at least k. -/
def discCutoff (s : ℝ) (q : ℕ) (f : ZMod (2 * q + 1) → ℝ) (k : ℕ) : Prop := ∀ n : ZMod (2 * q + 1), k ≤ n.valMinAbs.natAbs →
    0 ≤ f n ∧ 0 ≤ s * discFourier q f n
