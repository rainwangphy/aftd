import AFTD.Prelude
import AFTD.Kb.Tcs.GraphHasPropertyP
import AFTD.Kb.Tcs.GraphEdgeExpansion

/-!
# graph_property_p_edge_expansion

Topic: graphs   Node: 606821a501c3

Provenance: formalization of a published result. Source: arXiv:2612.24884 Theorem 3.1

If a finite simple graph G has property (P), then for every edge between u and v in G, the edge-expansion graph expa(G, (u, v)) also has property (P).
-/

private lemma graph_property_p_edge_expansion_TT :
    (Matrix.of fun i j : Fin 2 => if i ≠ j then (1:ℝ) else 0) *
      (Matrix.of fun i j : Fin 2 => if i ≠ j then (1:ℝ) else 0) = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

private lemma graph_property_p_edge_expansion_UTU
    {V : Type*} [Fintype V] [DecidableEq V] (u v : V) (huv : u ≠ v) (α : ℝ) :
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i ≠ j then (1:ℝ) else 0
    let U : Matrix V (Fin 2) ℝ := Matrix.of fun i j =>
      if j = 0 then (if i = u then (1:ℝ) else 0) else (if i = v then -α else 0)
    ∀ i j : V, (U * T * U.transpose) i j =
      if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then -α else 0 := by
  intro T U i j
  rw [Matrix.mul_apply]
  simp only [Fin.sum_univ_two, Matrix.mul_apply, U, T, Matrix.transpose_apply, Matrix.of_apply]
  split_ifs <;> simp_all

/-- Edge expansion preserves property (P) for simple graphs. -/
theorem graph_property_p_edge_expansion {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : graph_has_property_p G) (u v : V) (huv : G.Adj u v) : graph_has_property_p (graph_edge_expansion G u v) := by
  classical
  rcases hG with ⟨A, hAsymm, hAsupp, hAunit, hAdiag⟩
  have huv_ne : u ≠ v := huv.ne
  have hAuv_ne : A u v ≠ 0 := (hAsupp u v huv_ne).mpr huv
  let α : ℝ := A u v
  have hα_ne : α ≠ 0 := hAuv_ne
  let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i ≠ j then (1:ℝ) else 0
  let U : Matrix V (Fin 2) ℝ := Matrix.of fun i j =>
      if j = 0 then (if i = u then (1:ℝ) else 0) else (if i = v then -α else 0)
  let B : Matrix V V ℝ := A + U * T * U.transpose
  let M : Matrix (V ⊕ Fin 2) (V ⊕ Fin 2) ℝ := Matrix.fromBlocks B U U.transpose T
  have hTT : T * T = 1 := graph_property_p_edge_expansion_TT
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hAunit
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet
  have hTtrans : T.transpose = T := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T]
  have hUTUt_trans : (U * T * U.transpose).transpose = U * T * U.transpose := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hTtrans,
      Matrix.mul_assoc]
  have hBtrans : B.transpose = B := by
    simp [B, Matrix.transpose_add, hAsymm, hUTUt_trans]
  have hMtrans : M.transpose = M := by
    simp [M, Matrix.fromBlocks_transpose, hBtrans, hTtrans]
  have hA_comm : ∀ i j : V, A i j = A j i := by
    intro i j
    have := congrFun (congrFun hAsymm i) j
    simpa [Matrix.transpose_apply] using this.symm
  have hUTU : ∀ i j : V, (U * T * U.transpose) i j =
      if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then -α else 0 :=
    graph_property_p_edge_expansion_UTU u v huv_ne α
  have hB_apply : ∀ i j : V,
      B i j = A i j + (if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then -α else 0) := by
    intro i j
    simp [B, Matrix.add_apply, hUTU i j]
  have hsuppM : ∀ x y : V ⊕ Fin 2, x ≠ y →
      (M x y ≠ 0 ↔ (graph_edge_expansion G u v).Adj x y) := by
    intro x y hxy
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        have hij : i ≠ j := by intro h; exact hxy (by rw [h])
        simp only [M, Matrix.fromBlocks_apply₁₁, graph_edge_expansion]
        rw [hB_apply]
        by_cases hcase : (i = u ∧ j = v) ∨ (i = v ∧ j = u)
        · have hAij : A i j = α := by
            rcases hcase with ⟨hiu, hjv⟩ | ⟨hiv, hju⟩
            · rw [hiu, hjv]
            · rw [hiv, hju, hA_comm v u]
          rw [if_pos hcase, hAij]
          simp [hcase]
        · rw [if_neg hcase]
          simp only [add_zero, hcase, not_false_eq_true, and_true]
          exact hAsupp i j hij
      | inr k =>
        simp only [M, Matrix.fromBlocks_apply₁₂, graph_edge_expansion]
        fin_cases k
        · simp [U]
        · simp [U, hα_ne]
    | inr k =>
      cases y with
      | inl i =>
        simp only [M, Matrix.fromBlocks_apply₂₁, graph_edge_expansion]
        fin_cases k
        · simp [U]
        · simp [U, hα_ne]
      | inr l =>
        simp only [M, Matrix.fromBlocks_apply₂₂, graph_edge_expansion]
        fin_cases k <;> fin_cases l
        · exact absurd rfl hxy
        · simp [T]
        · simp [T]
        · exact absurd rfl hxy
  let N : Matrix (V ⊕ Fin 2) (V ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks (A⁻¹) (-(A⁻¹ * U * T)) (-(T * U.transpose * A⁻¹))
      (T + T * U.transpose * A⁻¹ * U * T)
  have hMN : M * N = 1 := by
    show Matrix.fromBlocks B U U.transpose T *
      Matrix.fromBlocks (A⁻¹) (-(A⁻¹ * U * T)) (-(T * U.transpose * A⁻¹))
        (T + T * U.transpose * A⁻¹ * U * T) = 1
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [B, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_neg, hAAinv]
      simp
    · simp only [B, Matrix.add_mul, Matrix.mul_neg, Matrix.mul_add, Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv_cancel_left A (U * T) hAdet]
      abel
    · simp only [Matrix.mul_neg, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc T T (U.transpose * A⁻¹), hTT, Matrix.one_mul]
      simp
    · simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.mul_assoc]
      rw [hTT, ← Matrix.mul_assoc T T (U.transpose * (A⁻¹ * (U * T))), hTT, Matrix.one_mul]
      abel
  have hMinv : M⁻¹ = N := Matrix.inv_eq_right_inv hMN
  have hdiag : ∀ x : V ⊕ Fin 2, M⁻¹ x x = 0 := by
    intro x
    rw [hMinv]
    cases x with
    | inl i =>
      simp [N, hAdiag i]
    | inr k =>
      simp only [N, Matrix.fromBlocks_apply₂₂]
      fin_cases k
      · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, T, U,
          Matrix.of_apply, Fin.sum_univ_two]
        simp [hAdiag]
      · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, T, U,
          Matrix.of_apply, Fin.sum_univ_two]
        simp [hAdiag]
  have hdetM : M.det ≠ 0 := by
    intro h
    have hdet1 : (M * N).det = 1 := by rw [hMN, Matrix.det_one]
    rw [Matrix.det_mul, h, zero_mul] at hdet1
    norm_num at hdet1
  have hunitM : IsUnit M :=
    (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdetM)
  exact ⟨M, hMtrans, hsuppM, hunitM, hdiag⟩
