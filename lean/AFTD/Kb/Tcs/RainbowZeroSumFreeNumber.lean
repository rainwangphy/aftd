import AFTD.Prelude
import AFTD.Kb.Tcs.IsRainbowZeroSumFree

/-!
# rainbow_zero_sum_free_number

Topic: combinatorics   Node: 896874de57df

Provenance: formalization of a published result. Source: arXiv:2612.30376 Definition 4.2

For any natural number m, c(m) is the maximum number of colours in a surjective rainbow-zero-sum-free colouring of (ZMod m) \ {0}.
-/

/-- The maximum number of colours c(m) in a rainbow-zero-sum-free colouring of (ZMod m) \ {0}. -/
noncomputable def rainbow_zero_sum_free_number (m : ℕ) : ℕ := sSup {c : ℕ | ∃ (φ : {x : ZMod m // x ≠ 0} → Fin c),
    Function.Surjective φ ∧ is_rainbow_zero_sum_free φ}
