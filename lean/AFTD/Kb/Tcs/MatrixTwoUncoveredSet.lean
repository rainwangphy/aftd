import AFTD.Prelude

/-!
# matrix_two_uncovered_set

Topic: graphs   Node: c18b48e44b4e

Provenance: formalization of a published result. Source: arXiv:2611.41469 Proposition 2.1

For any finite field Fq with decidable equality, matrix_two_uncovered_set Fq is the Finset of 2 × 2 matrices over Fq defined as the image of Finset.univ under the map t ↦ 1 + Matrix.single 0 1 t.
-/

/-- The set U_q of matrices I + t E₁₂ in M₂(Fq) whose sum with every element of D_q is invertible. -/
def matrix_two_uncovered_set (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq] : Finset (Matrix (Fin 2) (Fin 2) Fq) := Finset.univ.image (fun t : Fq => 1 + Matrix.single 0 1 t)
