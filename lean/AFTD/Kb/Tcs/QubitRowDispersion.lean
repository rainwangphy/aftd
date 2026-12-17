import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLossFlatPhaseBound

/-!
# qubit_row_dispersion

Topic: quantum   Node: 924c40977e49

Provenance: helper lemma. OP-3544, based on the compression objective of arXiv:2612.14414 Eq. (3). Row Gram matrices from the zero-diagonal rigidity argument, here evaluated at a minimum of total diagonal energy. IN-2187, experiments 65737, 65738, 65743, 65749, 65750, 65753 and 65755.

Given n−1 complex n by n matrices A_j, let B_i have rows given by row i of each A_j, with entry i set to zero. Define W_i as the matrix with one at (i,i) and zero elsewhere plus n B_iᴴ B_i. Let H_i=(I+W_i)⁻¹(I−W_i). Sum over i the squared Frobenius norm of H_i plus the squared Euclidean norm of its row i plus n times the squared Frobenius norm of B_i H_i.
-/

noncomputable def qubit_row_dispersion {n : ℕ}
    (A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin n,
    let B : Matrix (Fin (n-1)) (Fin n) ℂ := Matrix.of fun j k => QFlat.off (A j) i k
    let W : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.single i i (1:ℂ) + (n:ℂ) • (B.conjTranspose * B)
    let H := (1+W)⁻¹ * (1-W)
    (∑ k, ∑ l, Complex.normSq (H k l)) + (∑ l, Complex.normSq (H i l)) +
      (n:ℝ) * (∑ j, ∑ l, Complex.normSq ((B * H) j l))
