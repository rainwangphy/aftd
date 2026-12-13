import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLoss

/-!
# qubit_compression_loss_diagonal_family_ge

Topic: quantum   Node: bf45a4b714a0

Provenance: original. Related work: arXiv:2612.14414 (Rank-two scalar compressions and the dimension threshold for a correctable qubit), Proposition 3 shows that the diagonal algebra has no rank-two scalar compression (the loss is never 0). This gives the exact lower bound 2/n for the loss of every orthonormal basis of the traceless real diagonal matrices: the 'if' direction of the equality case of OP-3544 in diagonal coordinates.

For every natural number n ≥ 2, every d : Fin (n − 1) → Fin n → ℝ with ∑_a d j a = 0 for every j and ∑_a d i a * d j a = 1 if i = j and 0 otherwise (for all i, j), and every Q : Matrix (Fin n) (Fin 2) ℂ with Qᴴ * Q = 1, one has 2 / n ≤ qubit_compression_loss A Q, where A j is the diagonal matrix Matrix.diagonal (fun a => (d j a : ℂ)).
-/

theorem in1920_parseval_real (m : ℕ) (d : Fin m → Fin (m + 1) → ℝ)
    (h0 : ∀ j, ∑ a, d j a = 0) (horth : ∀ i j, ∑ a, d i a * d j a = if i = j then 1 else 0)
    (x : Fin (m + 1) → ℝ) (hx : ∑ a, x a = 0) :
    ∑ j, (∑ a, d j a * x a) ^ 2 = ∑ a, x a ^ 2 := by
  have hpos : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have hs : Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) = (m : ℝ) + 1 := Real.mul_self_sqrt hpos
  have hs0 : Real.sqrt ((m : ℝ) + 1) ≠ 0 := by
    intro h; rw [h] at hs; linarith
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun i a => Fin.cases (motive := fun _ => ℝ) (1 / Real.sqrt ((m : ℝ) + 1)) (fun j => d j a) i
  have hD0 : ∀ a, D 0 a = 1 / Real.sqrt ((m : ℝ) + 1) := fun a => rfl
  have hDs : ∀ j a, D (Fin.succ j) a = d j a := fun j a => rfl
  have hDDt : D * D.transpose = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [hD0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, if_true]
      field_simp
      push_cast
      nlinarith [hs]
    · simp only [hD0, hDs, ← Finset.mul_sum, h0, mul_zero]
      rw [if_neg (Fin.succ_ne_zero j').symm]
    · simp only [hD0, hDs, ← Finset.sum_mul, h0, zero_mul]
      rw [if_neg (Fin.succ_ne_zero i')]
    · simp only [hDs, horth, Fin.succ_inj]
  have hDtD : D.transpose * D = 1 := mul_eq_one_comm.mp hDDt
  have hnorm : (D.mulVec x) ⬝ᵥ (D.mulVec x) = x ⬝ᵥ x := by
    calc (D.mulVec x) ⬝ᵥ (D.mulVec x) = (D.transpose.mulVec (D.mulVec x)) ⬝ᵥ x := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = x ⬝ᵥ x := by rw [Matrix.mulVec_mulVec, hDtD, Matrix.one_mulVec]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ (f := fun i => (∑ a, D i a * x a) * (∑ a, D i a * x a))] at hnorm
  simp only [hD0, hDs, ← Finset.mul_sum, hx, mul_zero, zero_add] at hnorm
  simp only [pow_two]
  exact hnorm

theorem in1920_parseval (m : ℕ) (d : Fin m → Fin (m + 1) → ℝ)
    (h0 : ∀ j, ∑ a, d j a = 0) (horth : ∀ i j, ∑ a, d i a * d j a = if i = j then 1 else 0)
    (z : Fin (m + 1) → ℂ) (hz : ∑ a, z a = 0) :
    ∑ j, Complex.normSq (∑ a, (d j a : ℂ) * z a) = ∑ a, Complex.normSq (z a) := by
  have hre := in1920_parseval_real m d h0 horth (fun a => (z a).re)
    (by have := congrArg Complex.re hz; simpa using this)
  have him := in1920_parseval_real m d h0 horth (fun a => (z a).im)
    (by have := congrArg Complex.im hz; simpa using this)
  simp only [Complex.normSq_apply, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, Finset.sum_add_distrib, ← pow_two]
  rw [hre, him]

theorem in1920_tl_normsq (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (((X - (X.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).conjTranspose *
      (X - (X.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace).re
      = Complex.normSq (X 0 0 - X 1 1) / 2 + Complex.normSq (X 0 1) + Complex.normSq (X 1 0) := by
  have ht : X.trace / 2 = ((1 / 2 : ℝ) : ℂ) * (X 0 0 + X 1 1) := by
    rw [Matrix.trace_fin_two]; push_cast; ring
  rw [ht]
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Complex.normSq_apply, Matrix.one_apply]
  ring

theorem in1920_diag_core (m : ℕ) (d : Fin m → Fin (m + 1) → ℝ)
    (h0 : ∀ j, ∑ a, d j a = 0) (horth : ∀ i j, ∑ a, d i a * d j a = if i = j then 1 else 0)
    (Q : Matrix (Fin (m + 1)) (Fin 2) ℂ) (hQ : Q.conjTranspose * Q = 1) :
    qubit_compression_loss (fun j => Matrix.diagonal fun a => (d j a : ℂ)) Q
      = (1 / 2) * ∑ a, (Complex.normSq (Q a 0) + Complex.normSq (Q a 1)) ^ 2 := by
  have hent : ∀ (j : Fin m) (k l : Fin 2),
      (Q.conjTranspose * (Matrix.diagonal fun a => (d j a : ℂ)) * Q) k l
        = ∑ a, (d j a : ℂ) * (star (Q a k) * Q a l) := by
    intro j k l
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hq : ∀ k l : Fin 2, ∑ a, star (Q a k) * Q a l = if k = l then 1 else 0 := by
    intro k l
    have := congrFun (congrFun hQ k) l
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have key : ∀ a, Complex.normSq (star (Q a 0) * Q a 0 - star (Q a 1) * Q a 1) / 2
      + Complex.normSq (star (Q a 0) * Q a 1) + Complex.normSq (star (Q a 1) * Q a 0)
      = (1 / 2) * (Complex.normSq (Q a 0) + Complex.normSq (Q a 1)) ^ 2 := by
    intro a
    have e0 : star (Q a 0) * Q a 0 = ((Complex.normSq (Q a 0) : ℝ) : ℂ) := by
      rw [Complex.star_def]; exact (Complex.normSq_eq_conj_mul_self).symm
    have e1 : star (Q a 1) * Q a 1 = ((Complex.normSq (Q a 1) : ℝ) : ℂ) := by
      rw [Complex.star_def]; exact (Complex.normSq_eq_conj_mul_self).symm
    rw [e0, e1, ← Complex.ofReal_sub, Complex.normSq_ofReal, Complex.normSq_mul, Complex.normSq_mul]
    simp only [Complex.star_def, Complex.normSq_conj]
    ring
  unfold qubit_compression_loss
  simp only [in1920_tl_normsq, hent]
  have p1 := in1920_parseval m d h0 horth (fun a => star (Q a 0) * Q a 0 - star (Q a 1) * Q a 1)
    (by rw [Finset.sum_sub_distrib, hq, hq]; simp)
  have p2 := in1920_parseval m d h0 horth (fun a => star (Q a 0) * Q a 1) (by rw [hq]; simp)
  have p3 := in1920_parseval m d h0 horth (fun a => star (Q a 1) * Q a 0) (by rw [hq]; simp)
  simp only [mul_sub, Finset.sum_sub_distrib] at p1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, p1, p2, p3,
    Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => key a

theorem in1920_diag_ge (m : ℕ) (d : Fin m → Fin (m + 1) → ℝ)
    (h0 : ∀ j, ∑ a, d j a = 0) (horth : ∀ i j, ∑ a, d i a * d j a = if i = j then 1 else 0)
    (Q : Matrix (Fin (m + 1)) (Fin 2) ℂ) (hQ : Q.conjTranspose * Q = 1) :
    2 / (((m + 1 : ℕ) : ℝ)) ≤ qubit_compression_loss (fun j => Matrix.diagonal fun a => (d j a : ℂ)) Q := by
  rw [in1920_diag_core m d h0 horth Q hQ]
  have hq : ∀ k : Fin 2, ∑ a, Complex.normSq (Q a k) = 1 := by
    intro k
    have := congrFun (congrFun hQ k) k
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply, if_true] at this
    have h2 := congrArg Complex.re this
    simp only [Complex.re_sum, Complex.one_re] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun a _ => by simp [Complex.normSq_apply]
  have hsum : ∑ a, (Complex.normSq (Q a 0) + Complex.normSq (Q a 1)) = 2 := by
    rw [Finset.sum_add_distrib, hq, hq]; norm_num
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (m + 1))))
    (f := fun a => Complex.normSq (Q a 0) + Complex.normSq (Q a 1))
  rw [hsum] at hcs
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  nlinarith [hcs]

theorem qubit_compression_loss_diagonal_family_ge (n : ℕ) (hn : 2 ≤ n)
    (d : Fin (n - 1) → Fin n → ℝ)
    (h0 : ∀ j, ∑ a, d j a = 0) (horth : ∀ i j, ∑ a, d i a * d j a = if i = j then 1 else 0)
    (Q : Matrix (Fin n) (Fin 2) ℂ) (hQ : Q.conjTranspose * Q = 1) :
    2 / (n : ℝ) ≤ qubit_compression_loss (fun j => Matrix.diagonal fun a => (d j a : ℂ)) Q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact in1920_diag_ge m d h0 horth Q hQ
