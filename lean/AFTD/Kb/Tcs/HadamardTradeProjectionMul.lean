import AFTD.Prelude
import AFTD.Kb.Tcs.HadamardAllOnesRectangleAreaBound

/-!
# hadamard_trade_projection_mul

Topic: combinatorics   Node: b39c4126fbc3

Provenance: helper lemma. arXiv:2612.25699 Lemma 2.1

Let $S \in M_n(\mathbb{R})$ be a real Hadamard matrix of order $n$, and let $R, C \subseteq \{1, \dots, n\}$ be nonempty subsets such that $S_{ij} = 1$ for all $(i,j) \in R \times C$ and $|R||C| = n$. Let $p = |R|^{-1} \mathbf{1}_R \mathbf{1}_R^\top$. Then $p S = \mathbf{1}_R \mathbf{1}_C^\top$.
-/

/-- The projection onto 1_R multiplied by S equals the outer product 1_R 1_C^T when |R||C| = n (arXiv:2612.25699, Lemma 2.1). -/
theorem hadamard_trade_projection_mul
    (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.IsHadamard)
    (R C : Finset (Fin n)) (hR : R.Nonempty) (hC : C.Nonempty)
    (h_area : R.card * C.card = n)
    (h_ones : ∀ i ∈ R, ∀ j ∈ C, S i j = 1) :
    let oneR : Fin n → ℝ := fun i => if i ∈ R then 1 else 0
    let oneC : Fin n → ℝ := fun j => if j ∈ C then 1 else 0
    let p : Matrix (Fin n) (Fin n) ℝ := (R.card : ℝ)⁻¹ • Matrix.vecMulVec oneR oneR
    p * S = Matrix.vecMulVec oneR oneC := by
  intro oneR oneC p
  have h_bound := hadamard_all_ones_rectangle_area_bound n S hS R C hR hC h_ones
  obtain ⟨-, h_eq⟩ := h_bound
  obtain ⟨h_trans, -⟩ := h_eq h_area
  dsimp [p]
  rw [Matrix.smul_mul]
  rw [Matrix.vecMulVec_mul]
  rw [← Matrix.mulVec_transpose]
  change (R.card : ℝ)⁻¹ • Matrix.vecMulVec oneR (S.transpose.mulVec oneR) = Matrix.vecMulVec oneR oneC
  rw [h_trans]
  rw [Matrix.vecMulVec_smul]
  rw [smul_smul]
  have hR_pos : (R.card : ℝ) ≠ 0 := by
    have : R.card ≠ 0 := Finset.Nonempty.card_pos hR |>.ne'
    exact Nat.cast_ne_zero.mpr this
  rw [inv_mul_cancel₀ hR_pos]
  rw [one_smul]
