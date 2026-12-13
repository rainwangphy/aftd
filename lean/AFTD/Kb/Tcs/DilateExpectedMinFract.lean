import AFTD.Prelude

/-!
# dilate_expected_min_fract

Topic: combinatorics   Node: 4ccfec2f763d

Provenance: formalization of a published result. Source: scout/2611-36835-improved-bounds-for-non-vanishing-transversals.md:144

For a finite set of natural numbers A, dilate_expected_min_fract A is the integral over [0, 1) of the minimum over a in A of the fractional part of a * θ with respect to Lebesgue measure, and 0 if A is empty.
-/

/-- The expected value of min_{a ∈ A} {a θ} for θ uniform in [0, 1), defined as 0 for empty A. -/
noncomputable def dilate_expected_min_fract (A : Finset ℕ) : ℝ := if h : A.Nonempty then ∫ θ in Set.Ico (0 : ℝ) 1, A.inf' h (fun a => Int.fract ((a : ℝ) * θ)) else 0
