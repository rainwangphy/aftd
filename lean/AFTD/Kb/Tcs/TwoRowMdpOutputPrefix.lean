import AFTD.Prelude
import AFTD.Kb.Tcs.IsTwoRowMdpEncoder

/-!
# two_row_mdp_output_prefix

Topic: information   Node: 38f84d40d759

Provenance: helper lemma. arXiv:2612.26570, Theorem V.3. Supporting step in the two-row maximum distance profile construction.

For arbitrary polynomial row input u and generator G=A+B D with two rows over a field, output coordinate j has constant coefficient (u₀ A)_j and first coefficient (u₀ B+u₁ A)_j, where uᵢ denotes the input coefficient of degree i.
-/

theorem two_row_mdp_output_prefix {K : Type*} [Field K] {n : ℕ}
    (A B : Matrix (Fin 2) (Fin n) K) (u : Fin 2 → Polynomial K) (j : Fin n) :
    let G : Matrix (Fin 2) (Fin n) (Polynomial K) := Matrix.of fun i l =>
      Polynomial.C (A i l) + Polynomial.C (B i l) * Polynomial.X
    let v := G.vecMul u
    (v j).coeff 0 = (u 0).coeff 0 * A 0 j + (u 1).coeff 0 * A 1 j ∧
    (v j).coeff 1 = (u 0).coeff 0 * B 0 j + (u 1).coeff 0 * B 1 j +
      ((u 0).coeff 1 * A 0 j + (u 1).coeff 1 * A 1 j) := by
  intro G v
  simp only [v, G, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    mul_add, ← mul_assoc, Polynomial.coeff_add, Polynomial.coeff_mul_X_zero,
    Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
  constructor <;> ring
