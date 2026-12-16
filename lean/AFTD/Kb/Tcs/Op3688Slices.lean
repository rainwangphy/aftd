import AFTD.Prelude

/-!
# op_3688_slices

Topic: combinatorics   Node: 24470e8f7af6

Provenance: helper lemma. step towards op_3688_asymptotic_slicing_ratio_below_four_fifths

A family L : Fin m → AffineMap ℝ (Fin n → ℝ) ℝ of m affine hyperplanes slices every edge of the cube {-1,1}ⁿ: for every vertex x of the cube and every coordinate i, some L j takes opposite strict signs at x and at the neighbour of x in direction i.
-/

/-- Predicate: the family L slices all edges of Q_n (opposite strict signs at the endpoints of every edge). -/
def op_3688_slices (n m : ℕ) (L : Fin m → AffineMap ℝ (Fin n → ℝ) ℝ) : Prop := ∀ x y : Fin n → ℝ,
  ((∀ j : Fin n, x j = 1 ∨ x j = -1) ∧ ∃ i : Fin n, y = Function.update x i (-x i)) →
    ∃ j : Fin m, L j x * L j y < 0
