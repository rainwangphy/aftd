import AFTD.Prelude

/-!
# prefix_two_sparse_pair_overlap

Topic: combinatorics   Node: 89abdf130af8

Provenance: helper lemma. OP-4561, IN-2865. For prefix_two_sparse_signed_moment_barrier, a limitation on combining local signings by Fourier expansion.

On Boolean signings of a finite set, let p be real valued. Assume its unnormalized Walsh coefficients vanish at odd degrees and are nonnegative after multiplying by (−1)^k at degree 2k. For any two distinct coordinates, the absolute value of the sum of p squared times the product of the two signs is at most the sum of the absolute values of p times its translate by flipping those two bits.
-/

open Finset
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def prefix_two_sparse_bit (x : ι → Bool) (i : ι) : ℝ := if x i then -1 else 1

def prefix_two_sparse_flip (i j : ι) (x : ι → Bool) : ι → Bool :=
  fun k => if k = i ∨ k = j then !(x k) else x k

noncomputable def prefix_two_sparse_walsh (p : (ι → Bool) → ℝ) (S : Finset ι) : ℝ :=
  ∑ x, p x * ∏ i ∈ S, prefix_two_sparse_bit x i

omit [Fintype ι] [DecidableEq ι] in
theorem prefix_two_sparse_bit_abs (x : ι → Bool) (i : ι) : |prefix_two_sparse_bit x i| = 1 := by
  unfold prefix_two_sparse_bit
  split <;> simp

omit [Fintype ι] in
theorem prefix_two_sparse_flip_invol (i j : ι) : Function.Involutive (prefix_two_sparse_flip i j) := by
  intro x
  funext k
  by_cases h : k = i ∨ k = j <;> simp [prefix_two_sparse_flip, h]

omit [DecidableEq ι] in
private theorem pg_kernel (x y : ι → Bool) :
    (∑ S ∈ (univ : Finset ι).powerset,
        (∏ i ∈ S, prefix_two_sparse_bit x i) * (∏ i ∈ S, prefix_two_sparse_bit y i)) =
      if x = y then (2 : ℝ) ^ Fintype.card ι else 0 := by
  simp_rw [← prod_mul_distrib]
  rw [← prod_one_add]
  by_cases he : x = y
  · subst y
    have hx (i : ι) : 1 + prefix_two_sparse_bit x i * prefix_two_sparse_bit x i = 2 := by
      unfold prefix_two_sparse_bit
      split <;> norm_num
    simp [hx]
  · rw [if_neg he]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact he (funext h)
    apply prod_eq_zero (mem_univ i)
    unfold prefix_two_sparse_bit
    cases h₁ : x i <;> cases h₂ : y i <;> simp [h₁, h₂] at hi ⊢

theorem prefix_two_sparse_parseval (p q : (ι → Bool) → ℝ) :
    (∑ S ∈ (univ : Finset ι).powerset, prefix_two_sparse_walsh p S * prefix_two_sparse_walsh q S) =
      (2 : ℝ) ^ Fintype.card ι * ∑ x, p x * q x := by
  unfold prefix_two_sparse_walsh
  simp_rw [Finset.sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl ?_
  intro x _
  rw [sum_comm]
  have hxy (y : ι → Bool) :
      (∑ S ∈ (univ : Finset ι).powerset,
          (p x * ∏ i ∈ S, prefix_two_sparse_bit x i) * (q y * ∏ i ∈ S, prefix_two_sparse_bit y i)) =
        p x * q y * (if x = y then (2 : ℝ) ^ Fintype.card ι else 0) := by
    rw [← pg_kernel, mul_sum]
    refine sum_congr rfl ?_
    intro S _
    ring
  simp_rw [hxy]
  rw [sum_eq_single_of_mem x (mem_univ x)]
  · simp [mul_comm]
  · intro y _ hy
    simp [Ne.symm hy]

private theorem prefix_two_sparse_walsh_term (p : (ι → Bool) → ℝ)
    (h : ∀ S : Finset ι, if Even S.card then
      0 ≤ (-1:ℝ)^(S.card/2) * prefix_two_sparse_walsh p S else prefix_two_sparse_walsh p S = 0)
    (i j : ι) (ne : i ≠ j) (A : Finset ι) :
    let q := fun x => p x * (prefix_two_sparse_bit x i * prefix_two_sparse_bit x j)
    |prefix_two_sparse_walsh p A * prefix_two_sparse_walsh q A| =
      -(prefix_two_sparse_walsh (p ∘ prefix_two_sparse_flip i j) A * prefix_two_sparse_walsh q A) := by
  intro q
  have signed (S : Finset ι) : 0 ≤ (-1:ℝ)^(S.card/2) * prefix_two_sparse_walsh p S := by
    have hs := h S
    split at hs
    · exact hs
    · simp [hs]
  have same (S T : Finset ι) (hc : T.card = S.card) :
      0 ≤ prefix_two_sparse_walsh p S * prefix_two_sparse_walsh p T := by
    have hm := mul_nonneg (signed S) (signed T)
    rw [hc, mul_mul_mul_comm, ← mul_pow] at hm
    simpa using hm
  have opp (S T : Finset ι) (hc : T.card = S.card + 2) :
      prefix_two_sparse_walsh p S * prefix_two_sparse_walsh p T ≤ 0 := by
    have hm := mul_nonneg (signed S) (signed T)
    rw [show T.card / 2 = S.card / 2 + 1 by omega, pow_succ, mul_mul_mul_comm,
      ← mul_assoc ((-1:ℝ)^(S.card/2)) ((-1:ℝ)^(S.card/2)) (-1), ← mul_pow] at hm
    simpa using hm
  have shift (S T : Finset ι)
      (hc : ∀ x : ι → Bool, (prefix_two_sparse_bit x i * prefix_two_sparse_bit x j) * (∏ k ∈ S, prefix_two_sparse_bit x k) =
        ∏ k ∈ T, prefix_two_sparse_bit x k) : prefix_two_sparse_walsh q S = prefix_two_sparse_walsh p T := by
    unfold prefix_two_sparse_walsh q
    refine sum_congr rfl ?_
    intro x _
    rw [mul_assoc, hc]
  have flip (S : Finset ι) (e : ℝ)
      (hc : ∀ x : ι → Bool, (∏ k ∈ S, prefix_two_sparse_bit (prefix_two_sparse_flip i j x) k) =
        e * ∏ k ∈ S, prefix_two_sparse_bit x k) :
      prefix_two_sparse_walsh (p ∘ prefix_two_sparse_flip i j) S = e * prefix_two_sparse_walsh p S := by
    unfold prefix_two_sparse_walsh
    rw [mul_sum]
    symm
    refine Fintype.sum_bijective (prefix_two_sparse_flip i j) (prefix_two_sparse_flip_invol i j).bijective _ _ ?_
    intro x
    rw [Function.comp_apply, prefix_two_sparse_flip_invol i j x, hc]
    ring
  have bi (x : ι → Bool) : prefix_two_sparse_bit (prefix_two_sparse_flip i j x) i = -prefix_two_sparse_bit x i := by
    cases h₁ : x i <;> simp [prefix_two_sparse_flip, prefix_two_sparse_bit, h₁]
  have bj (x : ι → Bool) : prefix_two_sparse_bit (prefix_two_sparse_flip i j x) j = -prefix_two_sparse_bit x j := by
    cases h₁ : x j <;> simp [prefix_two_sparse_flip, prefix_two_sparse_bit, h₁]
  let B := (A.erase i).erase j
  have hi : i ∉ B := by simp [B]
  have hj : j ∉ B := by simp [B]
  have hij : i ∉ insert j B := by simp [ne, hi]
  have hb (x : ι → Bool) : (∏ k ∈ B, prefix_two_sparse_bit (prefix_two_sparse_flip i j x) k) =
      ∏ k ∈ B, prefix_two_sparse_bit x k := by
    refine prod_congr rfl ?_
    intro k hk
    have hx : ¬ (k = i ∨ k = j) := by
      rintro (rfl | rfl)
      · exact hi hk
      · exact hj hk
    simp [prefix_two_sparse_flip, prefix_two_sparse_bit, hx]
  have hdiag (x : ι → Bool) (k : ι) : prefix_two_sparse_bit x k = 1 ∨ prefix_two_sparse_bit x k = -1 := by
    unfold prefix_two_sparse_bit
    split <;> simp
  by_cases h₁ : i ∈ A <;> by_cases h₂ : j ∈ A
  · have ha : A = insert i (insert j B) := by
      have hj' : j ∈ A.erase i := mem_erase.mpr ⟨Ne.symm ne, h₂⟩
      simp only [B, insert_erase hj', insert_erase h₁]
    have hs := shift (insert i (insert j B)) B (by
      intro x
      rw [prod_insert hij, prod_insert hj]
      rcases hdiag x i with u | u <;> rcases hdiag x j with v | v <;> simp [u, v])
    have hf := flip (insert i (insert j B)) 1 (by
      intro x
      simp only [prod_insert hij, prod_insert hj, bi, bj, hb]
      ring)
    rw [ha, hs, hf, one_mul, abs_of_nonpos]
    rw [mul_comm]
    exact opp _ _ (by rw [card_insert_of_notMem hij, card_insert_of_notMem hj])
  · have ha : A = insert i B := by
      have hj' : j ∉ A.erase i := by simp [h₂]
      simp only [B, erase_eq_of_notMem hj', insert_erase h₁]
    have hs := shift (insert i B) (insert j B) (by
      intro x
      rw [prod_insert hi, prod_insert hj]
      rcases hdiag x i with u | u <;> simp [u])
    have hf := flip (insert i B) (-1) (by
      intro x
      simp only [prod_insert hi, bi, hb]
      ring)
    have hm := same (insert i B) (insert j B) (by
      rw [card_insert_of_notMem hi, card_insert_of_notMem hj])
    rw [ha, hs, hf, abs_of_nonneg hm]
    ring
  · have ha : A = insert j B := by
      simp only [B, erase_eq_of_notMem h₁, insert_erase h₂]
    have hs := shift (insert j B) (insert i B) (by
      intro x
      rw [prod_insert hj, prod_insert hi]
      rcases hdiag x j with u | u <;> simp [u])
    have hf := flip (insert j B) (-1) (by
      intro x
      simp only [prod_insert hj, bj, hb]
      ring)
    have hm := same (insert j B) (insert i B) (by
      rw [card_insert_of_notMem hj, card_insert_of_notMem hi])
    rw [ha, hs, hf, abs_of_nonneg hm]
    ring
  · have ha : A = B := by simp [B, erase_eq_of_notMem h₁, erase_eq_of_notMem h₂]
    have hs := shift B (insert i (insert j B)) (by
      intro x
      rw [prod_insert hij, prod_insert hj, mul_assoc])
    have hf := flip B 1 (by intro x; rw [hb, one_mul])
    rw [ha, hs, hf, one_mul, abs_of_nonpos]
    exact opp _ _ (by rw [card_insert_of_notMem hij, card_insert_of_notMem hj])

end

theorem prefix_two_sparse_pair_overlap {ι : Type} [Fintype ι] [DecidableEq ι] (p : (ι → Bool) → ℝ)
    (h : ∀ S : Finset ι, if Even S.card then
      0 ≤ (-1:ℝ)^(S.card/2) * prefix_two_sparse_walsh p S else prefix_two_sparse_walsh p S = 0)
    (i j : ι) (ne : i ≠ j) :
    |∑ x, (p x)^2 * (prefix_two_sparse_bit x i * prefix_two_sparse_bit x j)| ≤ ∑ x, |p x * p (prefix_two_sparse_flip i j x)| := by
  let q := fun x => p x * (prefix_two_sparse_bit x i * prefix_two_sparse_bit x j)
  let r := p ∘ prefix_two_sparse_flip i j
  have h₁ : |∑ S ∈ (univ : Finset ι).powerset, prefix_two_sparse_walsh p S * prefix_two_sparse_walsh q S| ≤
      -(∑ S ∈ (univ : Finset ι).powerset, prefix_two_sparse_walsh r S * prefix_two_sparse_walsh q S) := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [← sum_neg_distrib]
    apply le_of_eq
    refine sum_congr rfl ?_
    intro S _
    exact prefix_two_sparse_walsh_term p h i j ne S
  rw [prefix_two_sparse_parseval, prefix_two_sparse_parseval, abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^Fintype.card ι),
    ← mul_neg] at h₁
  have h₂ := (mul_le_mul_iff_of_pos_left (by positivity : 0 < (2:ℝ)^Fintype.card ι)).mp h₁
  have hp (x : ι → Bool) : (p x)^2 * (prefix_two_sparse_bit x i * prefix_two_sparse_bit x j) = p x * q x := by
    unfold q
    ring
  simp_rw [hp]
  apply h₂.trans
  apply (neg_le_abs _).trans
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun x _ => le_of_eq (by
    simp [q, r, abs_mul, prefix_two_sparse_bit_abs, mul_comm])
