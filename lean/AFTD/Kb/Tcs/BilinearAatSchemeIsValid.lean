import AFTD.Prelude
import AFTD.Kb.Tcs.BilinearAATScheme
import AFTD.Kb.Tcs.BilinearAatSchemeBlockTensor

/-!
# bilinear_aat_scheme_is_valid

Topic: algebraic_complexity   Node: 571cb5afe3d3

Provenance: formalization of a published result. Source: arXiv:2612.24224 Section 2.1, Equation (3)

A BilinearAATScheme s over a commutative ring R is valid if for all i, j : Fin b with i ≤ j, bilinear_aat_scheme_block_tensor s i j equals the Kronecker product Matrix.kroneckerMap (· * ·) (Matrix.single i j 1) 1.
-/

/-- Validity of a bilinear scheme for A Aᵀ: reconstructed block tensors match E_ij ⊗ I_b for all i ≤ j. -/
def bilinear_aat_scheme_is_valid {R : Type*} [CommRing R] {b g q : ℕ}
    (s : BilinearAATScheme b g q R) : Prop :=
  ∀ i j : Fin b, i ≤ j →
    bilinear_aat_scheme_block_tensor s i j =
      Matrix.kroneckerMap (· * ·) (Matrix.single i j 1) 1
