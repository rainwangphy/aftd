import AFTD.Prelude

/-!
# hadamard_all_ones_rectangle_area_bound

Topic: combinatorics   Node: b46b660b3b31

Provenance: helper lemma. arXiv:2612.25699 Lemma 2.1

Let $S \in M_n(\mathbb{R})$ be a real Hadamard matrix of order $n$, and let $R, C \subseteq \{1, \dots, n\}$ be nonempty subsets such that $S_{ij} = 1$ for all $(i,j) \in R \times C$. Then $|R||C| \le n$. If $|R||C| = n$, then $S^\top \mathbf{1}_R = |R| \mathbf{1}_C$ and $S \mathbf{1}_C = |C| \mathbf{1}_R$.
-/

/-- Area bound and equality conditions for an all-ones rectangle in a real Hadamard matrix (arXiv:2612.25699, Lemma 2.1). -/
theorem hadamard_all_ones_rectangle_area_bound
    (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.IsHadamard)
    (R C : Finset (Fin n)) (hR : R.Nonempty) (hC : C.Nonempty)
    (h_ones : ∀ i ∈ R, ∀ j ∈ C, S i j = 1) :
    R.card * C.card ≤ n ∧
    (R.card * C.card = n →
      Matrix.mulVec S.transpose (fun i => if i ∈ R then (1 : ℝ) else 0) =
        (R.card : ℝ) • (fun j => if j ∈ C then (1 : ℝ) else 0) ∧
      Matrix.mulVec S (fun j => if j ∈ C then (1 : ℝ) else 0) =
        (C.card : ℝ) • (fun i => if i ∈ R then (1 : ℝ) else 0)) := by
  have _ := hC
  let v : Fin n → ℝ := fun i => if i ∈ R then 1 else 0
  let u : Fin n → ℝ := fun j => if j ∈ C then 1 else 0
  let w : Fin n → ℝ := S.transpose.mulVec v
  have hw_C : ∀ j ∈ C, w j = (R.card : ℝ) := by
    intro j hj
    dsimp [w, Matrix.mulVec, Matrix.transpose, dotProduct, v]
    have h1 : (fun i : Fin n => S i j * if i ∈ R then (1 : ℝ) else 0) =
              (fun i : Fin n => if i ∈ R then S i j else 0) := by
      ext i; split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_ite_mem_eq]
    have h2 : (∑ i ∈ R, S i j) = ∑ i ∈ R, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact h_ones i hi j hj
    rw [h2]
    simp
  have hS_mul : S * S.transpose = (n : ℝ) • 1 := by
    have h := hS.mul_conjTranspose
    have hc : S.conjTranspose = S.transpose := by simp
    rw [hc] at h
    simpa using h
  have h_dot : w ⬝ᵥ w = (n : ℝ) * (R.card : ℝ) := by
    have h1 : (S.transpose.mulVec v) ⬝ᵥ (S.transpose.mulVec v) = v ⬝ᵥ (S * S.transpose).mulVec v := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
    rw [h1, hS_mul, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    unfold dotProduct
    dsimp [v]
    have h2 : ∀ i : Fin n, (if i ∈ R then (1 : ℝ) else 0) * (if i ∈ R then (1 : ℝ) else 0) =
        if i ∈ R then 1 else 0 := by
      intro i; split_ifs <;> ring
    simp_rw [h2]
    rw [Finset.sum_ite_mem_eq]
    simp
  have h_split : w ⬝ᵥ w = (∑ j ∈ C, (w j)^2) + (∑ j ∈ Cᶜ, (w j)^2) := by
    unfold dotProduct
    have : (fun j : Fin n => w j * w j) = fun j => (w j)^2 := by
      ext j; ring
    rw [this]
    exact (Finset.sum_add_sum_compl C (fun j => (w j)^2)).symm
  have h_sum_C : (∑ j ∈ C, (w j)^2) = (C.card : ℝ) * (R.card : ℝ)^2 := by
    have : (∑ j ∈ C, (w j)^2) = ∑ j ∈ C, (R.card : ℝ)^2 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hw_C j hj]
    rw [this, Finset.sum_const, nsmul_eq_mul]
  have h_sum_compl_nonneg : 0 ≤ ∑ j ∈ Cᶜ, (w j)^2 := by
    apply Finset.sum_nonneg
    intro j _
    positivity
  have h_ineq : (C.card : ℝ) * (R.card : ℝ)^2 ≤ (n : ℝ) * (R.card : ℝ) := by
    rw [← h_sum_C, ← h_dot, h_split]
    linarith
  have hR_pos : 0 < (R.card : ℝ) := by
    have : 0 < R.card := Finset.Nonempty.card_pos hR
    positivity
  have h_bound : R.card * C.card ≤ n := by
    have : (C.card : ℝ) * (R.card : ℝ) * (R.card : ℝ) ≤ (n : ℝ) * (R.card : ℝ) := by
      linarith [h_ineq]
    have h_le : (C.card : ℝ) * (R.card : ℝ) ≤ (n : ℝ) := le_of_mul_le_mul_right this hR_pos
    exact_mod_cast (by linarith [mul_comm (R.card : ℝ) (C.card : ℝ)] : (R.card * C.card : ℝ) ≤ n)
  refine ⟨h_bound, fun h_eq => ?_⟩
  have h_compl_zero : (∑ j ∈ Cᶜ, (w j)^2) = 0 := by
    have h_eq_real : (n : ℝ) = (R.card : ℝ) * (C.card : ℝ) := by exact_mod_cast h_eq.symm
    have : (n : ℝ) * (R.card : ℝ) = (C.card : ℝ) * (R.card : ℝ)^2 := by
      rw [h_eq_real]
      ring
    linarith [h_dot, h_split, h_sum_C]
  have hw_compl : ∀ j ∈ Cᶜ, w j = 0 := by
    intro j hj
    have h_nonneg : ∀ k ∈ Cᶜ, 0 ≤ (w k)^2 := fun _ _ => sq_nonneg _
    have h_le : (w j)^2 ≤ ∑ k ∈ Cᶜ, (w k)^2 := Finset.single_le_sum h_nonneg hj
    rw [h_compl_zero] at h_le
    have : (w j)^2 = 0 := by
      have : 0 ≤ (w j)^2 := sq_nonneg _
      linarith
    exact sq_eq_zero_iff.mp this
  have hw_eq : w = (R.card : ℝ) • u := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, u]
    split_ifs with hj
    · rw [hw_C j hj, mul_one]
    · rw [hw_compl j (Finset.mem_compl.mpr hj), mul_zero]
  have h_mul_v : Matrix.mulVec S u = (C.card : ℝ) • v := by
    have h1 : S.mulVec (S.transpose.mulVec v) = (S * S.transpose).mulVec v := by
      rw [Matrix.mulVec_mulVec]
    have h2 : S.mulVec (S.transpose.mulVec v) = S.mulVec ((R.card : ℝ) • u) := by
      exact congr_arg S.mulVec hw_eq
    have h3 : S.mulVec ((R.card : ℝ) • u) = (R.card : ℝ) • S.mulVec u := by
      rw [Matrix.mulVec_smul]
    have h4 : (S * S.transpose).mulVec v = (n : ℝ) • v := by
      rw [hS_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h5 : (R.card : ℝ) • S.mulVec u = (n : ℝ) • v := by
      rw [← h3, ← h2, h1, h4]
    have h6 : (n : ℝ) • v = (R.card : ℝ) • ((C.card : ℝ) • v) := by
      rw [← mul_smul]
      congr 1
      exact_mod_cast h_eq.symm
    have h7 : (R.card : ℝ) • S.mulVec u = (R.card : ℝ) • ((C.card : ℝ) • v) := by
      rw [h5, h6]
    ext i
    have := congr_fun h7 i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ (ne_of_gt hR_pos) this
  exact ⟨hw_eq, h_mul_v⟩
