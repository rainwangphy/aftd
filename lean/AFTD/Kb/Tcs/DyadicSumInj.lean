import AFTD.Prelude

/-!
# dyadic_sum_inj

Topic: combinatorics   Node: 9a74247a19fd

Provenance: helper lemma. arXiv:2612.40891, Lemma 11 proof

If two binary vectors f, g ∈ {0, 1}^n have the same dyadic expansion ∑_{i=0}^{n-1} (1/2)^{i+1} f_i = ∑_{i=0}^{n-1} (1/2)^{i+1} g_i, then f = g.
-/

private lemma dyadic_sum_inj_scaled_eq_ofDigits {n : ℕ} (f : Fin n → Fin 2) :
    (2 : ℝ) ^ n *
        (∑ i : Fin n, (1 / (2 : ℝ)) ^ (i.val + 1) * ((f i).val : ℝ))
      = ((Nat.ofDigits 2 (List.ofFn (fun i : Fin n => (f i.rev).val)) : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let f' : Fin n → Fin 2 := fun i => f i.castSucc
    have hsum := Fin.sum_univ_castSucc
      (fun i : Fin (n + 1) =>
        (1 / (2 : ℝ)) ^ (i.val + 1) * ((f i).val : ℝ))
    rw [hsum]
    have hfirst :
        (2 : ℝ) ^ (n + 1) *
            (∑ i : Fin n,
              (1 / (2 : ℝ)) ^ (i.castSucc.val + 1) *
                ((f i.castSucc).val : ℝ))
          = 2 * ((2 : ℝ) ^ n *
              (∑ i : Fin n,
                (1 / (2 : ℝ)) ^ (i.val + 1) * ((f' i).val : ℝ))) := by
      simp only [Fin.val_castSucc, f']
      rw [pow_succ]
      ring
    have hlast :
        (2 : ℝ) ^ (n + 1) *
            ((1 / (2 : ℝ)) ^ ((Fin.last n).val + 1) *
              ((f (Fin.last n)).val : ℝ))
          = ((f (Fin.last n)).val : ℝ) := by
      simp only [Fin.val_last]
      rw [← mul_assoc, ← mul_pow]
      norm_num
    rw [mul_add, hfirst, hlast]
    have hlist :
        List.ofFn (fun i : Fin (n + 1) => (f i.rev).val)
          = (f (Fin.last n)).val ::
              List.ofFn (fun i : Fin n => (f (i.rev.castSucc)).val) := by
      rw [List.ofFn_succ, Fin.rev_zero]
      congr 1
      apply congrArg List.ofFn
      funext i
      exact congrArg (fun j => (f j).val) (Fin.rev_succ i)
    rw [hlist]
    rw [Nat.ofDigits_cons]
    norm_num
    rw [ih (fun i : Fin n => f i.castSucc)]
    ring

/-- Injectivity of finite dyadic sums for binary vectors. -/
theorem dyadic_sum_inj {n : ℕ} (f g : Fin n → Fin 2)
    (h : (∑ i : Fin n, (1 / (2 : ℝ)) ^ (i.val + 1) * (f i : ℝ)) =
         ∑ i : Fin n, (1 / (2 : ℝ)) ^ (i.val + 1) * (g i : ℝ)) :
    f = g := by
  let Lf : List ℕ := List.ofFn (fun i : Fin n => (f i.rev).val)
  let Lg : List ℕ := List.ofFn (fun i : Fin n => (g i.rev).val)
  have hscaled : (2 : ℝ) ^ n *
      (∑ i : Fin n, (1 / (2 : ℝ)) ^ (i.val + 1) * ((f i).val : ℝ)) =
      (2 : ℝ) ^ n *
      (∑ i : Fin n, (1 / (2 : ℝ)) ^ (i.val + 1) * ((g i).val : ℝ)) := by
    rw [h]
  have hdigits_real : ((Nat.ofDigits 2 Lf : ℕ) : ℝ) = ((Nat.ofDigits 2 Lg : ℕ) : ℝ) := by
    rw [← dyadic_sum_inj_scaled_eq_ofDigits f,
      ← dyadic_sum_inj_scaled_eq_ofDigits g]
    exact hscaled
  have hdigits : Nat.ofDigits 2 Lf = Nat.ofDigits 2 Lg := Nat.cast_injective hdigits_real
  have hlen : Lf.length = Lg.length := by simp [Lf, Lg]
  have hLf : ∀ l ∈ Lf, l < 2 := by
    intro l hl
    dsimp [Lf] at hl
    rw [List.mem_ofFn] at hl
    obtain ⟨i, rfl⟩ := hl
    exact (f i.rev).isLt
  have hLg : ∀ l ∈ Lg, l < 2 := by
    intro l hl
    dsimp [Lg] at hl
    rw [List.mem_ofFn] at hl
    obtain ⟨i, rfl⟩ := hl
    exact (g i.rev).isLt
  have hLeq : Lf = Lg :=
    Nat.ofDigits_inj_of_len_eq (by norm_num : 1 < 2) hlen hLf hLg hdigits
  have hfun : (fun i : Fin n => (f i.rev).val) =
      (fun i : Fin n => (g i.rev).val) := by
    exact List.ofFn_inj.mp hLeq
  funext i
  apply Fin.ext
  have hval := congrFun hfun i.rev
  simpa using hval
