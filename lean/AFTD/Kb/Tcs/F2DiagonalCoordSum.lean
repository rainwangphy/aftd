import AFTD.Prelude

/-!
# f2_diagonal_coord_sum

Topic: combinatorics   Node: 4b83bb96760b

Provenance: formalization of a published result. Source: arXiv:2612.27199, Section 3, Eq. (6)

For a function f : F_2^n x F_2^n -> F_2, the diagonal coordinate summation sigma f : F_2^n -> F_2 is defined by (sigma f)(d) = sum_{x in F_2^n} f(x, x+d).
-/

/-- The diagonal coordinate summation operator sigma sending f to (sigma f)(d) = sum_x f(x, x+d). -/
def f2_diagonal_coord_sum {n : ℕ} (f : ((Fin n → ZMod 2) × (Fin n → ZMod 2)) → ZMod 2) : (Fin n → ZMod 2) → ZMod 2 := fun d => ∑ x : Fin n → ZMod 2, f (x, x + d)
