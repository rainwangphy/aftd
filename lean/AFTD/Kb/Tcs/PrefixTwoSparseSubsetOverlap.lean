import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixTwoSparsePairOverlap

/-!
# prefix_two_sparse_subset_overlap

Topic: combinatorics   Node: ac2212060ded

Provenance: helper lemma. OP-4561, IN-2865. For the Fourier test on local signings motivated by section 4 of arXiv:2202.02217. Extends the two-bit method of prefix_two_sparse_signed_moment_barrier by taking all subsets for prefix_two_sparse_full_period.

For a real function p on the signings of a finite set, assume the Walsh coefficients vanish at odd sizes and their product with (−1)^k is nonnegative at size 2k. For any subset D, the absolute value of the sum over signings of p squared times the product of the signs in D is at most the sum over signings of the absolute value of p times its translate by flipping all bits in D.
-/

open Finset
open scoped symmDiff

def prefix_two_sparse_set_flip {ι : Type} [DecidableEq ι] (D : Finset ι) (x : ι → Bool) : ι → Bool :=
  fun i => if i ∈ D then !(x i) else x i

theorem prefix_two_sparse_set_flip_invol {ι : Type} [DecidableEq ι] (D : Finset ι) :
    Function.Involutive (prefix_two_sparse_set_flip D) := by
  intro x
  funext i
  by_cases hi : i ∈ D <;> simp [prefix_two_sparse_set_flip, hi]

private theorem pf_disjoint {ι : Type} [DecidableEq ι] (D A : Finset ι) :
    Disjoint (D \ A) (A \ D) := by
  refine Finset.disjoint_left.mpr ?_
  intro i hi hj
  exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1

-- The factors on the intersection occur twice and cancel.
private theorem pf_character_mul {ι : Type} [DecidableEq ι] (D A : Finset ι)
    (x : ι → Bool) :
    (∏ i ∈ D, prefix_two_sparse_bit x i) * (∏ i ∈ A, prefix_two_sparse_bit x i) =
      ∏ i ∈ (D ∆ A), prefix_two_sparse_bit x i := by
  have hs : (∏ i ∈ A ∩ D, prefix_two_sparse_bit x i) *
      (∏ i ∈ A ∩ D, prefix_two_sparse_bit x i) = 1 := by
    rw [← abs_mul_abs_self, Finset.abs_prod]
    simp [prefix_two_sparse_bit_abs]
  rw [← prod_inter_mul_prod_sdiff D A (prefix_two_sparse_bit x),
    ← prod_inter_mul_prod_sdiff A D (prefix_two_sparse_bit x),
    inter_comm D A, Finset.symmDiff_def, prod_union (pf_disjoint D A),
    mul_mul_mul_comm, hs, one_mul]

private theorem pf_character_flip {ι : Type} [DecidableEq ι] (D A : Finset ι)
    (x : ι → Bool) :
    (∏ i ∈ A, prefix_two_sparse_bit (prefix_two_sparse_set_flip D x) i) =
      (-1 : ℝ)^((A ∩ D).card) * ∏ i ∈ A, prefix_two_sparse_bit x i := by
  calc
    _ = ∏ i ∈ A, ((if i ∈ D then (-1 : ℝ) else 1) * prefix_two_sparse_bit x i) := by
      refine prod_congr rfl ?_
      intro i _
      by_cases hi : i ∈ D <;> cases h : x i <;> simp [prefix_two_sparse_set_flip, prefix_two_sparse_bit, hi, h]
    _ = _ := by
      rw [prod_mul_distrib, Finset.prod_ite_mem A D (fun _ => (-1 : ℝ)), prod_const]

-- The sign of a nonzero product of the two Walsh coefficients is determined
-- by the size of D and the number of coordinates of A flipped by D.
private theorem pf_character_sign {ι : Type} [DecidableEq ι] (D A : Finset ι)
    (ha : Even A.card) (hb : Even (D ∆ A).card) :
    (-1 : ℝ)^(A.card / 2) * (-1)^((D ∆ A).card / 2) =
      (-1 : ℝ)^(D.card / 2) * (-1)^((A ∩ D).card) := by
  have hd := card_sdiff_add_card_inter D A
  have hc := card_sdiff_add_card_inter A D
  rw [inter_comm D A] at hd
  have hdiff : (D ∆ A).card = (D \ A).card + (A \ D).card := by
    rw [Finset.symmDiff_def, card_union_of_disjoint (pf_disjoint D A)]
  obtain ⟨a, ha'⟩ := ha
  obtain ⟨b, hb'⟩ := hb
  have he : A.card / 2 + (D ∆ A).card / 2 + 2 * (A ∩ D).card =
      D.card / 2 + (A ∩ D).card + 2 * (A.card / 2) := by omega
  simpa only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one] using
    congrArg (fun k : ℕ => (-1 : ℝ)^k) he

private theorem pf_subset_term {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : (ι → Bool) → ℝ)
    (h : ∀ S : Finset ι, if Even S.card then
      0 ≤ (-1:ℝ)^(S.card/2) * prefix_two_sparse_walsh p S else prefix_two_sparse_walsh p S = 0)
    (D A : Finset ι) :
    let q := fun x => p x * ∏ i ∈ D, prefix_two_sparse_bit x i
    |prefix_two_sparse_walsh p A * prefix_two_sparse_walsh q A| =
      (-1 : ℝ)^(D.card/2) *
        (prefix_two_sparse_walsh (p ∘ prefix_two_sparse_set_flip D) A * prefix_two_sparse_walsh q A) := by
  intro q
  have shift : prefix_two_sparse_walsh q A = prefix_two_sparse_walsh p (D ∆ A) := by
    unfold prefix_two_sparse_walsh q
    refine sum_congr rfl ?_
    intro x _
    rw [mul_assoc, pf_character_mul]
  have flip : prefix_two_sparse_walsh (p ∘ prefix_two_sparse_set_flip D) A =
      (-1 : ℝ)^((A ∩ D).card) * prefix_two_sparse_walsh p A := by
    unfold prefix_two_sparse_walsh
    rw [mul_sum]
    symm
    refine Fintype.sum_bijective (prefix_two_sparse_set_flip D) (prefix_two_sparse_set_flip_invol D).bijective _ _ ?_
    intro x
    rw [Function.comp_apply, prefix_two_sparse_set_flip_invol D x, pf_character_flip]
    ring
  rw [shift, flip]
  have ha := h A
  have hb := h (D ∆ A)
  by_cases ea : Even A.card
  · rw [if_pos ea] at ha
    by_cases eb : Even (D ∆ A).card
    · rw [if_pos eb] at hb
      have hp := mul_nonneg ha hb
      rw [mul_mul_mul_comm, pf_character_sign D A ea eb] at hp
      simpa only [abs_mul, abs_neg_one_pow, one_mul, mul_assoc] using abs_of_nonneg hp
    · rw [if_neg eb] at hb
      simp [hb]
  · rw [if_neg ea] at ha
    simp [ha]

theorem prefix_two_sparse_subset_overlap {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : (ι → Bool) → ℝ)
    (h : ∀ S : Finset ι, if Even S.card then
      0 ≤ (-1:ℝ)^(S.card/2) * prefix_two_sparse_walsh p S else prefix_two_sparse_walsh p S = 0)
    (D : Finset ι) :
    |∑ x, (p x)^2 * (∏ i ∈ D, prefix_two_sparse_bit x i)| ≤
      ∑ x, |p x * p (prefix_two_sparse_set_flip D x)| := by
  let q := fun x => p x * ∏ i ∈ D, prefix_two_sparse_bit x i
  let r := p ∘ prefix_two_sparse_set_flip D
  have h₁ : |∑ S ∈ (univ : Finset ι).powerset,
      prefix_two_sparse_walsh p S * prefix_two_sparse_walsh q S| ≤
      |∑ S ∈ (univ : Finset ι).powerset,
      prefix_two_sparse_walsh r S * prefix_two_sparse_walsh q S| := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ = (-1 : ℝ)^(D.card/2) * ∑ S ∈ (univ : Finset ι).powerset,
            prefix_two_sparse_walsh r S * prefix_two_sparse_walsh q S := by
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro S _
        exact pf_subset_term p h D S
      _ ≤ _ := by
        apply (le_abs_self _).trans
        exact le_of_eq (by rw [abs_mul, abs_neg_one_pow, one_mul])
  have hc : 0 < (2 : ℝ)^Fintype.card ι := by positivity
  simp only [prefix_two_sparse_parseval, abs_mul, abs_of_pos hc] at h₁
  have h₂ := (mul_le_mul_iff_of_pos_left hc).mp h₁
  have hp (x : ι → Bool) :
      (p x)^2 * (∏ i ∈ D, prefix_two_sparse_bit x i) = p x * q x := by
    unfold q
    ring
  simp_rw [hp]
  apply h₂.trans
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum ?_
  intro x _
  exact le_of_eq (by
    simp [q, r, abs_mul, Finset.abs_prod, prefix_two_sparse_bit_abs, mul_comm])
