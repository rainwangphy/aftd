import AFTD.Prelude

/-!
# poly_fibre_triple_sum

Topic: combinatorics   Node: 0b1c1db49829

Provenance: helper lemma. step towards max_permanent_polystochastic_order_three

For a real (n+1)-dimensional matrix A of order 3, T(A) is the sum over all fibres parallel to the last coordinate of the product of the three entries of the fibre.
-/

/-- Sum of triple products within fibres parallel to the last coordinate (the quantity T of the paper). -/
noncomputable def poly_fibre_triple_sum {n : ℕ} (A : (Fin (n + 1) → Fin 3) → ℝ) : ℝ := ∑ β : Fin n → Fin 3,
    A (Fin.snoc β (0 : Fin 3)) * A (Fin.snoc β (1 : Fin 3)) * A (Fin.snoc β (2 : Fin 3))
