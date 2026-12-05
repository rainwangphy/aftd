import AFTD.Prelude

/-!
# matrix_two_d_set

Topic: graphs   Node: b9b01bde93de

Provenance: formalization of a published result. Source: arXiv:2611.41469 Proposition 2.1

For any finite field Fq with decidable equality, matrix_two_d_set Fq is the Finset of 2 × 2 matrices over Fq defined as the union of {0}, the image of Finset.univ under the map t ↦ 1 + Matrix.single 0 1 t, and the image of (Finset.univ \ {0, 1, -1}) under the map s ↦ s • (1 : Matrix (Fin 2) (Fin 2) Fq).
-/

/-- The dominating set D_q in M₂(Fq) consisting of 0, I + t E₁₂, and sI for s ∉ {0, 1, -1}. -/
def matrix_two_d_set (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq] : Finset (Matrix (Fin 2) (Fin 2) Fq) := {0} ∪ (Finset.univ.image (fun t : Fq => 1 + Matrix.single 0 1 t)) ∪ ((Finset.univ \ {0, 1, -1}).image (fun s : Fq => s • (1 : Matrix (Fin 2) (Fin 2) Fq)))
