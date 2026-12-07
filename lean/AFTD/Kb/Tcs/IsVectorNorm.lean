import AFTD.Prelude

/-!
# IsVectorNorm

Topic: combinatorics   Node: 841f55d59c0e

Provenance: formalization of a published result. Source: arXiv:2612.04183 Section 2

A real-valued function on a real vector space is a vector norm if it vanishes only at zero, is absolutely homogeneous under scalar multiplication, and satisfies the triangle inequality.
-/

/-- A predicate asserting that a function p : V → ℝ satisfies the axioms of a vector norm. -/
def IsVectorNorm {V : Type*} [AddCommGroup V] [Module ℝ V] (p : V → ℝ) : Prop := (∀ x, p x = 0 ↔ x = 0) ∧
  (∀ (a : ℝ) (x : V), p (a • x) = |a| * p x) ∧
  (∀ x y, p (x + y) ≤ p x + p y)
