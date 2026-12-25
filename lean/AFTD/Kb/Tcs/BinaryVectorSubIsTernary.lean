import AFTD.Prelude

/-!
# binary_vector_sub_is_ternary

Topic: combinatorics   Node: c2a60c89c023

Provenance: helper lemma. arXiv:2612.39091 Lemma 2.1

The difference of any two binary vectors x, y in {0, 1}^n is a ternary vector with components in {-1, 0, 1}.
-/

/-- The difference of binary vectors is ternary. -/
lemma binary_vector_sub_is_ternary (n : ℕ) (x y : Fin n → ℤ)
    (hx : ∀ j, x j = 0 ∨ x j = 1) (hy : ∀ j, y j = 0 ∨ y j = 1) :
    ∀ j : Fin n, (x - y) j = -1 ∨ (x - y) j = 0 ∨ (x - y) j = 1 := by
  intro j
  rw [Pi.sub_apply]
  rcases hx j with h1 | h1 <;> rcases hy j with h2 | h2 <;> rw [h1, h2] <;> norm_num
