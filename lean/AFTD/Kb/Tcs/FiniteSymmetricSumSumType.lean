import AFTD.Prelude

/-!
# finite_symmetric_sum_sum_type

Topic: graphs   Node: 32d1f5758c67

Provenance: helper lemma. Finite pair-sum decomposition toward OP-2435, arXiv:2611.34295.

The ordered pair sum of a symmetric rational function on a sum type splits into the two within-part sums and twice the cross-part sum.
-/

open Finset

theorem finite_symmetric_sum_sum_type {A B : Type*} [Fintype A] [Fintype B]
    (f : (A ⊕ B) → (A ⊕ B) → ℚ) (hsym : ∀ x y, f x y = f y x) :
    (∑ x, ∑ y, f x y)/2 =
      (∑ x : A, ∑ y : A, f (.inl x) (.inl y))/2 +
      (∑ x : B, ∑ y : B, f (.inr x) (.inr y))/2 +
      ∑ x : A, ∑ y : B, f (.inl x) (.inr y) := by
  classical
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
  have heq : (∑ x : B, ∑ y : A, f (.inr x) (.inl y)) =
      ∑ y : A, ∑ x : B, f (.inl y) (.inr x) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    apply Finset.sum_congr rfl
    intro x hx
    exact hsym _ _
  rw [heq]
  ring
