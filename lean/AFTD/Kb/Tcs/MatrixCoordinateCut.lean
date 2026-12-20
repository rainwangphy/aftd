import AFTD.Prelude

/-!
# matrix_coordinate_cut

Topic: quantum   Node: 3b5f06ec1918

Provenance: helper lemma. Definition for OP-4063, the comparison of qubit coherence with skew matrix cuts.

The square matrix retaining Sᵢⱼ if i belongs to A and j lies outside A, with zeros elsewhere.
-/

/-- The square matrix retaining Sᵢⱼ if i belongs to A and j lies outside A, with zeros elsewhere. -/
def matrix_coordinate_cut {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ)
    (A : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i ∈ A ∧ j ∉ A then S i j else 0
