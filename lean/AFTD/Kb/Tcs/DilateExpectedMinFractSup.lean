import AFTD.Prelude
import AFTD.Kb.Tcs.DilateExpectedMinFract

/-!
# dilate_expected_min_fract_sup

Topic: combinatorics   Node: be0abf80c027

Provenance: formalization of a published result. Source: scout/2611-36835-improved-bounds-for-non-vanishing-transversals.md:717

For any natural number n, dilate_expected_min_fract_sup n is the supremum of the expected minimum fractional part dilate_expected_min_fract A as A ranges over all n-element subsets of positive natural numbers.
-/

/-- The supremum of the expected minimum fractional part over all n-element subsets of positive natural numbers. -/
noncomputable def dilate_expected_min_fract_sup (n : ℕ) : ℝ := sSup {dilate_expected_min_fract A | (A : Finset ℕ) (_ : A.card = n) (_ : ∀ a ∈ A, 0 < a)}
