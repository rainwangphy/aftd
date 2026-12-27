import AFTD.Prelude

/-!
# OrderTypeHomogeneous6

Topic: combinatorics   Node: b996f257f4ad

Provenance: helper lemma. step towards op_4491_alternating_tverberg_five_six_eq_forty_one

A set p : Fin n → ℝ⁵ of n points is order-type homogeneous in the sense of the alternating Tverberg problem: every sorted 6-tuple of points has the same orientation (all determinants positive, or all negative).
-/

/-- Order-type homogeneity of n points in ℝ⁵: all ordered 6-tuples have the same orientation sign. -/
def OrderTypeHomogeneous6 (n : ℕ) (p : Fin n → (Fin 5 → ℝ)) : Prop := (∀ f : Fin 6 ↪o Fin n, (0 : ℝ) < Matrix.det (fun (i : Fin 6) (j : Fin 6) ↦
      Fin.cases (1 : ℝ) (fun (k : Fin 5) ↦ p (f j) k) i)) ∨
   (∀ f : Fin 6 ↪o Fin n, Matrix.det (fun (i : Fin 6) (j : Fin 6) ↦
      Fin.cases (1 : ℝ) (fun (k : Fin 5) ↦ p (f j) k) i) < (0 : ℝ))
