import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLoss

/-!
# qubit_compression_loss_le_of_zero_diagonal

Topic: quantum   Node: d938e6b756c8

Provenance: helper lemma. serves qubit_compression_loss_le_of_common_zero_diagonal_basis (OP-3544): the case of the standard basis

For every natural number n ≥ 2 and every family A : Fin (n − 1) → Matrix (Fin n) (Fin n) ℂ of Hermitian matrices such that every diagonal entry A j a a is 0 and trace(A j * A j) = 1 for every j, there exists Q : Matrix (Fin n) (Fin 2) ℂ with Qᴴ * Q = 1 and qubit_compression_loss A Q ≤ 2 / n.
-/

theorem in1920_frame {n : Type*} [Fintype n] [DecidableEq n] (c : Fin 2 → n) (M : Matrix n n ℂ) :
    (Matrix.of fun (i : n) (k : Fin 2) => if i = c k then (1 : ℂ) else 0).conjTranspose * M *
      (Matrix.of fun (i : n) (k : Fin 2) => if i = c k then (1 : ℂ) else 0) = M.submatrix c c := by
  ext k l
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, apply_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem in1920_two (X : Matrix (Fin 2) (Fin 2) ℂ) (h00 : X 0 0 = 0) (h11 : X 1 1 = 0)
    (h10 : X 1 0 = star (X 0 1)) :
    (((X - (X.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).conjTranspose *
      (X - (X.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace).re = 2 * Complex.normSq (X 0 1) := by
  have ht : X.trace = 0 := by simp [Matrix.trace_fin_two, h00, h11]
  simp [ht, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h00, h11, h10, Complex.normSq_apply]
  ring

theorem qubit_compression_loss_le_of_zero_diagonal (n : ℕ) (hn : 2 ≤ n)
    (A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ) (hH : ∀ j, (A j).IsHermitian)
    (hd : ∀ j a, A j a a = 0) (h1 : ∀ j, (A j * A j).trace = 1) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Q.conjTranspose * Q = 1 ∧ qubit_compression_loss A Q ≤ 2 / (n : ℝ) := by
  classical
  by_contra hcon
  push_neg at hcon
  have hnpos : (0 : ℝ) < n := by positivity
  -- value on a coordinate frame
  have hval : ∀ a b : Fin n, a ≠ b → 2 / (n : ℝ) < ∑ j, 2 * Complex.normSq (A j a b) := by
    intro a b hab
    have hiso : (Matrix.of fun (i : Fin n) (k : Fin 2) => if i = ![a, b] k then (1 : ℂ) else 0).conjTranspose *
        (Matrix.of fun (i : Fin n) (k : Fin 2) => if i = ![a, b] k then (1 : ℂ) else 0) = 1 := by
      have := in1920_frame ![a, b] (1 : Matrix (Fin n) (Fin n) ℂ)
      rw [Matrix.mul_one] at this
      rw [this]
      ext k l
      fin_cases k <;> fin_cases l <;> simp [Matrix.one_apply, hab, Ne.symm hab]
    have h := hcon _ hiso
    have heq : qubit_compression_loss A (Matrix.of fun (i : Fin n) (k : Fin 2) => if i = ![a, b] k then (1 : ℂ) else 0)
        = ∑ j, 2 * Complex.normSq (A j a b) := by
      unfold qubit_compression_loss
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [in1920_frame]
      rw [in1920_two _ (by simp [hd]) (by simp [hd]) (by simpa using ((hH j).apply b a).symm)]
      simp
    rwa [heq] at h
  -- total
  have htot : ∑ a : Fin n, ∑ b : Fin n, ∑ j, 2 * Complex.normSq (A j a b) = 2 * ((n : ℝ) - 1) := by
    have hj : ∀ j, ∑ a : Fin n, ∑ b : Fin n, Complex.normSq (A j a b) = 1 := by
      intro j
      have h := congrArg Complex.re (h1 j)
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum, Complex.one_re] at h
      rw [← h]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← (hH j).apply b a]
      simp [Complex.normSq_apply]
    calc ∑ a : Fin n, ∑ b : Fin n, ∑ j, 2 * Complex.normSq (A j a b)
        = ∑ j, 2 * ∑ a : Fin n, ∑ b : Fin n, Complex.normSq (A j a b) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = 2 * ((n : ℝ) - 1) := by
          simp only [hj, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Nat.cast_sub (by omega)]; ring
  have hlow : ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, (2 / (n : ℝ)) < ∑ a : Fin n, ∑ b : Fin n, ∑ j, 2 * Complex.normSq (A j a b) := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    refine Finset.sum_lt_sum_of_nonempty hne fun a _ => ?_
    have hsplit : ∑ b : Fin n, ∑ j, 2 * Complex.normSq (A j a b) = ∑ b ∈ Finset.univ.erase a, ∑ j, 2 * Complex.normSq (A j a b) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      simp [hd]
    rw [hsplit]
    have hne2 : ((Finset.univ : Finset (Fin n)).erase a).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ a)]
      simp; omega
    exact Finset.sum_lt_sum_of_nonempty hne2 fun b hb => hval a b (Finset.ne_of_mem_erase hb).symm
  rw [htot] at hlow
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlow
  rw [Nat.cast_sub (by omega)] at hlow
  have : (n : ℝ) * (((n : ℝ) - ((1 : ℕ) : ℝ)) * (2 / (n : ℝ))) = 2 * ((n : ℝ) - 1) := by
    field_simp; push_cast; ring
  linarith
