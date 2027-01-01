import AFTD.Prelude

/-!
# f3_line_count

Topic: combinatorics   Node: 615200c4db48

Provenance: formalization of a published result. Source: arXiv:2612.49715, Conjecture 1.1, Section 1, definition of L(S).

For n natural and a finite subset S of the space of functions from Fin n to ZMod 3, f3_line_count S is the number of three-element subsets T of S such that the sum of their elements is the zero vector.
-/

/-- For n natural and a finite subset S of the space of functions from Fin n to ZMod 3, f3_line_count S is the number of three-element subsets T of S such that the sum of their elements is the zero vector. -/
def f3_line_count {n : ℕ} (S : Finset (Fin n → ZMod 3)) : ℕ :=
  ((S.powersetCard 3).filter (fun T => ∑ x ∈ T, x = 0)).card
