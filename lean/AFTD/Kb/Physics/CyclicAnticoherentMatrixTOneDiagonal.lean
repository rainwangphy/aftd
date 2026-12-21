import AFTD.Prelude
import AFTD.Kb.Physics.CyclicAnticoherentMatrix

/-!
# cyclic_anticoherent_matrix_t_one_diagonal

Topic: quantum_mechanics   Node: 4702150abeca

Provenance: formalization of a published result. Source: OP-4070

For every natural number N ≥ 2 and every unit complex sequence z : Fin (N + 1) → ℂ with ‖z k‖ = 1 for all k, both diagonal entries of (2 : ℂ) • (cyclic_anticoherent_matrix 1 N z * (cyclic_anticoherent_matrix 1 N z).conjTranspose) are equal to 1.
-/

private lemma cyclic_anticoherent_matrix_t_one_diagonal_term (w : ℂ) (hw : ‖w‖ = 1) (r : ℝ)
    (hr : 0 ≤ r) :
    (w * (Real.sqrt r : ℂ)) * star (w * (Real.sqrt r : ℂ)) = (r : ℂ) := by
  rw [star_mul']
  have hsqrt : star ((Real.sqrt r : ℂ)) = (Real.sqrt r : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [hsqrt]
  have hw1 : w * star w = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hw]
    norm_num
  have hs2 : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  calc w * (Real.sqrt r : ℂ) * (star w * (Real.sqrt r : ℂ))
      = (w * star w) * ((Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)) := by ring
    _ = 1 * (r : ℂ) := by rw [hw1, hs2]
    _ = (r : ℂ) := by ring

private lemma cyclic_anticoherent_matrix_t_one_diagonal_sum_val (N : ℕ) :
    (2 : ℝ) * (∑ x : Fin N, (x.val : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) := by
  have hnat : (∑ i ∈ Finset.range N, i) * 2 = N * (N - 1) := Finset.sum_range_id_mul_two N
  have h1 : (∑ x : Fin N, (x.val : ℝ)) = ∑ i ∈ Finset.range N, (i : ℝ) := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [Finset.mem_range] at hi
    simp [hi]
  rw [h1]
  calc (2 : ℝ) * (∑ i ∈ Finset.range N, (i : ℝ))
      = ((∑ i ∈ Finset.range N, i : ℕ) : ℝ) * 2 := by push_cast; ring
    _ = ((N * (N - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (N : ℝ) * ((N : ℝ) - 1) := by
        rcases Nat.eq_zero_or_pos N with h | h
        · subst h; norm_num
        · rw [Nat.cast_mul, Nat.cast_sub h, Nat.cast_one]

private lemma cyclic_anticoherent_matrix_t_one_diagonal_real0 (N : ℕ) (hN : 1 ≤ N) :
    (2 : ℝ) * (∑ x : Fin N, (((N - x.val : ℕ) : ℝ) / ((N : ℝ) * ((N : ℝ) + 1)))) = 1 := by
  have hc : ((N : ℝ) * ((N : ℝ) + 1)) ≠ 0 := by
    have h0 : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    positivity
  rw [← Finset.sum_div, ← mul_div_assoc]
  have hsum : (∑ x : Fin N, ((N - x.val : ℕ) : ℝ)) =
      (N : ℝ) * (N : ℝ) - (∑ x : Fin N, (x.val : ℝ)) := by
    have h : ∀ x : Fin N, ((N - x.val : ℕ) : ℝ) = (N : ℝ) - (x.val : ℝ) := by
      intro x; rw [Nat.cast_sub (le_of_lt x.isLt)]
    rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_sub_distrib, Finset.sum_const]
    simp
  rw [hsum]
  have h3 : 2 * ((N : ℝ) * (N : ℝ) - ∑ x : Fin N, (x.val : ℝ)) = (N : ℝ) * ((N : ℝ) + 1) := by
    nlinarith [cyclic_anticoherent_matrix_t_one_diagonal_sum_val N]
  rw [h3, div_self hc]

private lemma cyclic_anticoherent_matrix_t_one_diagonal_real1 (N : ℕ) (hN : 1 ≤ N) :
    (2 : ℝ) * (∑ x : Fin N, (((x.val + 1 : ℕ) : ℝ) / ((N : ℝ) * ((N : ℝ) + 1)))) = 1 := by
  have hc : ((N : ℝ) * ((N : ℝ) + 1)) ≠ 0 := by
    have h0 : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    positivity
  rw [← Finset.sum_div, ← mul_div_assoc]
  have hsum : (∑ x : Fin N, ((x.val + 1 : ℕ) : ℝ)) =
      (∑ x : Fin N, (x.val : ℝ)) + (N : ℝ) := by
    have h : ∀ x : Fin N, ((x.val + 1 : ℕ) : ℝ) = (x.val : ℝ) + 1 := by
      intro x; push_cast; ring
    rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_add_distrib]
    congr 1
    simp
  rw [hsum]
  have h3 : 2 * ((∑ x : Fin N, (x.val : ℝ)) + (N : ℝ)) = (N : ℝ) * ((N : ℝ) + 1) := by
    nlinarith [cyclic_anticoherent_matrix_t_one_diagonal_sum_val N]
  rw [h3, div_self hc]

private lemma cyclic_anticoherent_matrix_t_one_diagonal_ratio0 (N : ℕ) (hN : 1 ≤ N) (x : Fin N) :
    ((↑(1:ℕ) * ↑((N - 1).choose x.val) : ℝ) / ((↑N + 1) * ↑(N.choose x.val))) =
    ((N - x.val : ℕ) : ℝ) / ((N : ℝ) * ((N : ℝ) + 1)) := by
  have hNm : N - 1 + 1 = N := by omega
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hchpos : (0:ℝ) < (N.choose x.val : ℝ) := by
    exact_mod_cast Nat.choose_pos (le_of_lt x.isLt)
  have hden1 : ((N:ℝ) + 1) * (N.choose x.val : ℝ) ≠ 0 :=
    mul_ne_zero (by positivity) hchpos.ne'
  have hden2 : (N:ℝ) * ((N:ℝ) + 1) ≠ 0 := mul_ne_zero hNpos.ne' (by positivity)
  rw [div_eq_div_iff hden1 hden2]
  have hchoose : ((N - 1).choose x.val : ℝ) * (N : ℝ) =
      (N.choose x.val : ℝ) * ((N - x.val : ℕ) : ℝ) := by
    have h := Nat.choose_mul_succ_eq (N - 1) x.val
    rw [hNm] at h
    exact_mod_cast h
  rw [show ↑(1:ℕ) * ↑((N - 1).choose x.val) = ((N - 1).choose x.val : ℝ) by simp]
  calc ((N - 1).choose x.val : ℝ) * ((N : ℝ) * ((N : ℝ) + 1))
        = (((N - 1).choose x.val : ℝ) * (N : ℝ)) * ((N : ℝ) + 1) := by ring
    _ = ((N.choose x.val : ℝ) * ((N - x.val : ℕ) : ℝ)) * ((N : ℝ) + 1) := by rw [hchoose]
    _ = ((N - x.val : ℕ) : ℝ) * (((N : ℝ) + 1) * (N.choose x.val : ℝ)) := by ring

private lemma cyclic_anticoherent_matrix_t_one_diagonal_ratio1 (N : ℕ) (hN : 1 ≤ N) (x : Fin N) :
    ((↑(1:ℕ) * ↑((N - 1).choose x.val) : ℝ) / ((↑N + 1) * ↑(N.choose x.val.succ))) =
    (((x.val + 1 : ℕ) : ℝ)) / ((N : ℝ) * ((N : ℝ) + 1)) := by
  have hNm : N - 1 + 1 = N := by omega
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hchpos : (0:ℝ) < (N.choose x.val.succ : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : x.val + 1 ≤ N)
  have hden1 : ((N:ℝ) + 1) * (N.choose x.val.succ : ℝ) ≠ 0 :=
    mul_ne_zero (by positivity) hchpos.ne'
  have hden2 : (N:ℝ) * ((N:ℝ) + 1) ≠ 0 := mul_ne_zero hNpos.ne' (by positivity)
  rw [div_eq_div_iff hden1 hden2]
  have hchooseNat : (N - 1).choose x.val * N = N.choose x.val.succ * (x.val + 1) := by
    have h1 := Nat.choose_mul_succ_eq (N - 1) x.val
    rw [hNm] at h1
    have h2 := Nat.choose_succ_right_eq N x.val
    rw [h2]
    exact h1
  have hchoose : ((N - 1).choose x.val : ℝ) * (N : ℝ) =
      (N.choose x.val.succ : ℝ) * (((x.val + 1 : ℕ)) : ℝ) := by
    exact_mod_cast hchooseNat
  rw [show ↑(1:ℕ) * ↑((N - 1).choose x.val) = ((N - 1).choose x.val : ℝ) by simp]
  calc ((N - 1).choose x.val : ℝ) * ((N : ℝ) * ((N : ℝ) + 1))
        = (((N - 1).choose x.val : ℝ) * (N : ℝ)) * ((N : ℝ) + 1) := by ring
    _ = ((N.choose x.val.succ : ℝ) * (((x.val + 1 : ℕ)) : ℝ)) * ((N : ℝ) + 1) := by rw [hchoose]
    _ = (((x.val + 1 : ℕ) : ℝ)) * (((N : ℝ) + 1) * (N.choose x.val.succ : ℝ)) := by ring

/-- For t = 1 and any N >= 2, the diagonal entries of 2 * B * B* are identically 1 for every unit phase vector. -/
theorem cyclic_anticoherent_matrix_t_one_diagonal (N : ℕ) (hN : 2 ≤ N) (z : Fin (N + 1) → ℂ) (hz : ∀ k, ‖z k‖ = 1) (i : Fin 2) :
    ((2 : ℂ) • (cyclic_anticoherent_matrix 1 N z * (cyclic_anticoherent_matrix 1 N z).conjTranspose)) i i = 1 := by
  have h1 : 1 ≤ N := by omega
  have hNm : N - 1 + 1 = N := by omega
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul]
  rw [← Equiv.sum_comp (finCongr hNm).symm
    (fun j : Fin (N - 1 + 1) => cyclic_anticoherent_matrix 1 N z i j * star (cyclic_anticoherent_matrix 1 N z i j))]
  fin_cases i
  · simp only [finCongr_symm_apply_coe, Nat.choose_zero_right, zero_add, cyclic_anticoherent_matrix,
      Fin.is_lt, Nat.lt_succ_of_lt, dif_pos]
    have hr0 : ∀ x : Fin N,
        0 ≤ ((↑(1:ℕ) * ↑((N - 1).choose x.val) : ℝ) / ((↑N + 1) * ↑(N.choose x.val))) :=
      fun x => by positivity
    simp only [cyclic_anticoherent_matrix_t_one_diagonal_term _ (hz _), hr0]
    rw [← Complex.ofReal_sum]
    simp only [Finset.sum_congr rfl
      (fun x (_ : x ∈ Finset.univ) => cyclic_anticoherent_matrix_t_one_diagonal_ratio0 N h1 x)]
    exact_mod_cast cyclic_anticoherent_matrix_t_one_diagonal_real0 N h1
  · simp only [finCongr_symm_apply_coe, Nat.choose_self, cyclic_anticoherent_matrix,
      Nat.one_add, Fin.is_lt, Nat.succ_lt_succ_iff, dif_pos]
    have hr1 : ∀ x : Fin N,
        0 ≤ ((↑(1:ℕ) * ↑((N - 1).choose x.val) : ℝ) / (((↑N : ℝ) + 1) * ↑(N.choose x.val.succ))) :=
      fun x => by positivity
    simp only [cyclic_anticoherent_matrix_t_one_diagonal_term _ (hz _), hr1]
    rw [← Complex.ofReal_sum]
    simp only [Finset.sum_congr rfl
      (fun x (_ : x ∈ Finset.univ) => cyclic_anticoherent_matrix_t_one_diagonal_ratio1 N h1 x)]
    exact_mod_cast cyclic_anticoherent_matrix_t_one_diagonal_real1 N h1
