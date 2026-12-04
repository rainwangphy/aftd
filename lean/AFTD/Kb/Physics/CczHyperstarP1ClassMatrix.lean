import AFTD.Prelude

/-!
# ccz_hyperstar_p1_class_matrix

Topic: quantum_mechanics   Node: dc5612a8e818

Provenance: helper lemma. step towards uniform_ccz_hyperstar_randomized_negativity_one

The 8×8 integer sign matrix K(x,y) = [y_1 = 1] (-1)^{y_2 x_3} · [x_1 = 1] (-1)^{x_2 y_3} on parity classes x, y ∈ Fin 2 × Fin 2 × Fin 2, the common value (up to the global 2^{-(2m+1)}) of every entry of the p = 1 partial-transpose matrix in parity class (x, y).
-/

/-- The 8x8 sign matrix recording the partial-transpose entry on each pair of parity classes. -/
def ccz_hyperstar_p1_class_matrix : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ := Matrix.of fun (x y : Fin 2 × Fin 2 × Fin 2) =>
    (if y.1 = 1 then (-1 : ℂ) ^ ((y.2.1 : ℕ) * (x.2.2 : ℕ)) else 1) *
    (if x.1 = 1 then (-1 : ℂ) ^ ((x.2.1 : ℕ) * (y.2.2 : ℕ)) else 1)
