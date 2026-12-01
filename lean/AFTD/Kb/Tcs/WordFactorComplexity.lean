import AFTD.Prelude
import AFTD.Kb.Tcs.WordFactors

/-!
# word_factor_complexity

Topic: combinatorics   Node: c1ca6b9f6ae7

Provenance: formalization of a published result. Source: arXiv:2611.35538, Section 1

Given a type A, an infinite word w : ℕ → A, and a natural number n : ℕ, word_factor_complexity w n is defined as Set.ncard (word_factors w n), the number of distinct length-n factors (as lists in List A) of w.
-/

/-- The factor complexity p_w(n) of an infinite word w at length n is the number of distinct length-n factors (as lists in List A). -/
noncomputable def word_factor_complexity {A : Type*} (w : ℕ → A) (n : ℕ) : ℕ := Set.ncard (word_factors w n)
