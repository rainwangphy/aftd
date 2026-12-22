import AFTD.Prelude

/-!
# is_odd_majority

Topic: combinatorics   Node: 6a166e21e79c

Provenance: formalization of a published result. Source: scout/2612-30196-thirty-conjectures-in-boolean-function-analysis.md:323

For a function g : (Fin n → Bool) → ℝ on the Boolean cube, is_odd_majority g asserts that there exist a subset S : Finset (Fin n) and a weight function w : Fin n → ℝ such that the cardinality of S is odd, w i = 1 ∨ w i = -1 for every i ∈ S, and for all x : Fin n → Bool, g x = Real.sign (∑ i ∈ S, w i * (if x i then (1 : ℝ) else -1)).
-/

/-- Predicate stating that g is an odd majority function on the Boolean cube. -/
def is_odd_majority {n : ℕ} (g : (Fin n → Bool) → ℝ) : Prop := ∃ (S : Finset (Fin n)) (w : Fin n → ℝ),
    Odd S.card ∧ (∀ i ∈ S, w i = 1 ∨ w i = -1) ∧
      ∀ x : Fin n → Bool, g x = Real.sign (∑ i ∈ S, w i * (if x i then (1 : ℝ) else -1))
