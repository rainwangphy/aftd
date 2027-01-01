import AFTD.Prelude

/-!
# hypermetric_two_block_inverse

Topic: combinatorics   Node: eb28b3dcd018

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

For B with rows (9/32,9/16,1,3/4), (9/16,9/32,1,3/4), (1,1,1/2,1), (3/4,3/4,1,3/8), the entrywise reciprocal C is PSD. Every solution of Cy=e₂ in zero-based indices has y₂=2/3 with 4y₂<6B₂₂.
-/

open Matrix Finset in
theorem hypermetric_two_block_inverse :
    let B : Fin 4 → Fin 4 → ℝ := ![![9/32,9/16,1,3/4],![9/16,9/32,1,3/4],![1,1,1/2,1],![3/4,3/4,1,3/8]]
    (Matrix.of fun j l => (B j l)⁻¹).PosSemidef ∧
    ∀ y : Fin 4 → ℝ, (∀ k, (∑ l, y l / B k l) = if k = 2 then 1 else 0) →
      y 2 = 2/3 ∧ 4 * y 2 < 3 * (2 * B 2 2) := by
  intro B
  constructor
  · apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [B]
    · intro v
      have e : star v ⬝ᵥ (Matrix.of fun j l => (B j l)⁻¹) *ᵥ v =
          (v 0+v 1+v 2+v 3)^2 + 7/9*(v 0+v 1)^2 + 1/3*(v 0+v 3)^2 +
          1/3*(v 1+v 3)^2 + 13/9*((v 0)^2+(v 1)^2) + (v 2)^2 + (v 3)^2 := by
        norm_num [dotProduct,mulVec,Fin.sum_univ_succ,B]
        simp only [show v (Fin.succ 2) = v 3 by rfl]
        ring
      rw [e]
      positivity
  · intro y h
    have a := h 0
    have b := h 1
    have c := h 2
    have d := h 3
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at a b c d
    change y 0 / (9/32) + (y 1 / (9/16) + (y 2 / 1 + y 3 / (3/4))) = 0 at a
    change y 0 / (9/16) + (y 1 / (9/32) + (y 2 / 1 + y 3 / (3/4))) = 0 at b
    change y 0 / 1 + (y 1 / 1 + (y 2 / (1/2) + y 3 / 1)) = 1 at c
    change y 0 / (3/4) + (y 1 / (3/4) + (y 2 / 1 + y 3 / (3/8))) = 0 at d
    change y 2 = 2/3 ∧ 4*y 2 < 3*(2*(1/2))
    constructor <;> linarith
