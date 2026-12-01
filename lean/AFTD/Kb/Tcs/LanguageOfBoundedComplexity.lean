import AFTD.Prelude
import AFTD.Kb.Tcs.WordFactors
import AFTD.Kb.Tcs.WordFactorComplexity

/-!
# language_of_bounded_complexity

Topic: combinatorics   Node: ab5499fb13b6

Provenance: formalization of a published result. Source: arXiv:2611.35538, Section 1

Given a type A, a function f : ℕ → ℝ, and a natural number n : ℕ, language_of_bounded_complexity A f n is defined as the union ⋃ (w : ℕ → A) (_ : ∀ ℓ : ℕ, 1 ≤ ℓ → (word_factor_complexity w ℓ : ℝ) ≤ f ℓ), word_factors w n, which is the set of all lists in List A that are length-n factors of some infinite word w whose factor complexity satisfies (word_factor_complexity w ℓ : ℝ) ≤ f ℓ for all ℓ ≥ 1.
-/

/-- The set L_n(f) of length-n factors (as lists in List A) of infinite words whose factor complexity is bounded by f(ℓ) for all ℓ ≥ 1. -/
def language_of_bounded_complexity (A : Type*) (f : ℕ → ℝ) (n : ℕ) : Set (List A) := ⋃ (w : ℕ → A) (_ : ∀ ℓ : ℕ, 1 ≤ ℓ → (word_factor_complexity w ℓ : ℝ) ≤ f ℓ), word_factors w n
