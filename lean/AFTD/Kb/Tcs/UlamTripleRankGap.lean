import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTripleStrongSquare
import AFTD.Kb.Tcs.UlamThreeKernelGap
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_triple_rank_gap

Topic: combinatorics   Node: cae2f883394d

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. Beyond positive semidefinite kernels in ulam_three_kernel_gap. Experiments 97685, 97686, 97688, 97689 and 97690. Block size k allows fractional rank bounds over arbitrary fields.

For n≥5 any matrix over a field indexed by k copies of each permutation, with identity blocks on the diagonal and zero blocks between different words sharing an ordered triple, has rank at least 11k n!/60. This is ten percent above the rank needed for the sharp size bound.
-/

namespace URGap
open Finset Matrix
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]

private def mask (R : Type) [Field R] (S : Finset ι) : Matrix ι ι R :=
  Matrix.diagonal fun i => if i ∈ S then 1 else 0

private lemma mask_rank (S : Finset ι) : (mask K S).rank = S.card := by
  classical
  simp [mask, Matrix.rank_diagonal]

private lemma mask_id (M : Matrix ι ι K) (S : Finset ι)
    (h : ∀ i ∈ S, ∀ j ∈ S, M i j = if i = j then 1 else 0) :
    mask K S * M * mask K S = mask K S := by
  ext i j
  unfold mask
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply]
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · simp [hi, hj, h i hi j hj]
    · have hij : i ≠ j := fun e => hj (e ▸ hi)
      simp [hj, hij]
  · simp [hi]

omit [DecidableEq ι] in
private lemma rank_sum_le (U V : Matrix ι ι K) :
    (U + V).rank ≤ U.rank + V.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le U.mulVecLin V.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

-- The projection M D fixes its own range and annihilates the remaining columns.
private lemma residual_rank (M D : Matrix ι ι K) (h : D * M * D = D) :
    D.rank + (M - M * D * M).rank ≤ M.rank := by
  let P := M * D
  let E := M - P * M
  have hDP : D * P = D := by
    dsimp only [P]
    rw [← Matrix.mul_assoc, h]
  have hPP : P * P = P := by
    change (M * D) * P = M * D
    rw [Matrix.mul_assoc, hDP]
  have hPE : P * E = 0 := by
    dsimp only [E]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc P P M, hPP, sub_self]
  have hr : D.rank ≤ P.rank := by
    calc
      D.rank = (D * P).rank := by rw [hDP]
      _ ≤ P.rank := Matrix.rank_mul_le_right _ _
  have hd : Disjoint (LinearMap.range P.mulVecLin) (LinearMap.range E.mulVecLin) := by
    rw [Submodule.disjoint_def]
    rintro x ⟨u, hu⟩ ⟨v, hv⟩
    calc
      x = P.mulVecLin x := by
        simp only [← hu, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPP]
      _ = 0 := by
        simp only [← hv, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPE,
          Matrix.zero_mulVec]
  change D.rank + E.rank ≤ M.rank
  refine (Nat.add_le_add_right hr E.rank).trans ?_
  unfold Matrix.rank
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, hd.eq_bot, finrank_bot, add_zero]
  apply Submodule.finrank_mono
  refine sup_le ?_ ?_
  · dsimp only [P]
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · have he : E = M * (1 - D * M) := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]
    rw [he, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

private lemma mask_chain_zero (A B C : Finset ι) (M : Matrix ι ι K)
    (hz : ∀ i ∈ C, ∀ j ∈ A, ∀ k ∈ B, ∀ l ∈ C, M i j * M j k * M k l = 0) :
    mask K C * ((M * mask K A) * ((M * mask K B) * M)) * mask K C = 0 := by
  ext i l
  unfold mask
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply]
  by_cases hi : i ∈ C
  · by_cases hl : l ∈ C
    · rw [if_pos hi, if_pos hl, one_mul, mul_one, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Matrix.mul_diagonal]
      by_cases hj : j ∈ A
      · rw [if_pos hj, mul_one, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [Matrix.mul_diagonal]
        by_cases hk : k ∈ B
        · rw [if_pos hk, mul_one, ← mul_assoc, hz i hi j hj k hk l hl]
        · simp [hk]
      · simp [hj]
    · simp [hl]
  · simp [hi]

/-- Three identity submatrices with no nonzero three-step path from C via A and B back to C. -/
lemma three_set_rank (A B C : Finset ι) (M : Matrix ι ι K)
    (hA : ∀ i ∈ A, ∀ j ∈ A, M i j = if i = j then 1 else 0)
    (hB : ∀ i ∈ B, ∀ j ∈ B, M i j = if i = j then 1 else 0)
    (hC : ∀ i ∈ C, ∀ j ∈ C, M i j = if i = j then 1 else 0)
    (hz : ∀ i ∈ C, ∀ j ∈ A, ∀ k ∈ B, ∀ l ∈ C, M i j * M j k * M k l = 0) :
    A.card + B.card + C.card ≤ 2 * M.rank := by
  let a := mask K A
  let b := mask K B
  let c := mask K C
  let U := M - M * a * M
  let V := M - M * b * M
  have hU : A.card + U.rank ≤ M.rank := by
    simpa only [mask_rank, U, a] using residual_rank M a (mask_id M A hA)
  have hV : B.card + V.rank ≤ M.rank := by
    simpa only [mask_rank, V, b] using residual_rank M b (mask_id M B hB)
  have h0 : c * ((M * a) * ((M * b) * M)) * c = 0 := mask_chain_zero A B C M hz
  have hc : c * M * c = c := mask_id M C hC
  have huv : U + (M * a) * V = M - (M * a) * ((M * b) * M) := by
    dsimp only [U, V]
    rw [Matrix.mul_sub, sub_add_sub_cancel]
  have hsplit : c * U * c + c * ((M * a) * V) * c = c := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, huv, Matrix.mul_sub, Matrix.sub_mul,
      hc, h0, sub_zero]
  have hW : C.card ≤ U.rank + V.rank := by
    calc
      C.card = c.rank := (mask_rank (K := K) C).symm
      _ = (c * U * c + c * ((M * a) * V) * c).rank := by rw [hsplit]
      _ ≤ (c * U * c).rank + (c * ((M * a) * V) * c).rank := rank_sum_le _ _
      _ ≤ U.rank + V.rank := Nat.add_le_add
        ((Matrix.rank_mul_le_left (c * U) c).trans (Matrix.rank_mul_le_right c U))
        ((Matrix.rank_mul_le_left (c * ((M * a) * V)) c).trans
          ((Matrix.rank_mul_le_right c ((M * a) * V)).trans (Matrix.rank_mul_le_right (M * a) V)))
  omega

end URGap

namespace URGap
open Finset UBound
def first (p : UFive.Raw) := decide (p 0 < p 2 ∧ p 2 < p 1)
def second (p : UFive.Raw) := decide (p 3 < p 2 ∧ p 2 < p 4)
def middle (p : UFive.Raw) := decide (p 0 < p 2 ∧ p 1 < p 2 ∧ p 2 < p 3 ∧ p 2 < p 4)
lemma count : UFive.vol first + UFive.vol second + UFive.vol middle = 44 := by decide +kernel

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
def through (p : UFive.Raw) (x y : UFive.X) : Prop := p x < p 2 ∧ p 2 < p y

lemma gap (p : ι → UFive.W) (M : Matrix ι ι K)
    (good : ∀ (g : UFive.W) (i j : ι) (x y : UFive.X), through (UFive.label p g i) x y →
      through (UFive.label p g j) x y → M i j = if i = j then 1 else 0) :
    11 * Fintype.card ι ≤ 60 * M.rank := by
  let sets : Fin 3 → UFive.Raw → Bool := ![first,second,middle]
  obtain ⟨g,hg⟩ := UFive.pick p sets (fun _ => 1)
  have hv : (∑ i, 1 * UFive.vol (sets i)) = 44 := by
    simp [sets,Fin.sum_univ_succ,← add_assoc,count]
  rw [hv] at hg
  let p' := UFive.label p g
  let A := UFive.cell p g first
  let B := UFive.cell p g second
  let C := UFive.cell p g middle
  have he : (∑ i, 1 * (UFive.cell p g (sets i)).card) = A.card + B.card + C.card := by
    simp [sets,Fin.sum_univ_succ,A,B,C,add_assoc]
  rw [he] at hg
  have a (j : ι) (hj : j ∈ A) : through (p' j) 0 1 := by unfold through; exact of_decide_eq_true (mem_filter.mp hj).2
  have b (k : ι) (hk : k ∈ B) : through (p' k) 3 4 := by unfold through; exact of_decide_eq_true (mem_filter.mp hk).2
  have c (i : ι) (hi : i ∈ C) :
      p' i 0 < p' i 2 ∧ p' i 1 < p' i 2 ∧ p' i 2 < p' i 3 ∧ p' i 2 < p' i 4 :=
    of_decide_eq_true (mem_filter.mp hi).2
  have z (i : ι) (hi : i ∈ C) (j : ι) (hj : j ∈ A)
      (k : ι) (hk : k ∈ B) (l : ι) (hl : l ∈ C) : M i j * M j k * M k l = 0 := by
    obtain ⟨i0,i1,i3,i4⟩ := c i hi
    obtain ⟨l0,l1,l3,l4⟩ := c l hl
    obtain ⟨j0,j1⟩ := a j hj
    obtain ⟨k3,k4⟩ := b k hk
    have inj (u : ι) : Function.Injective (p' u) := (p u).symm.injective.comp g.injective
    rcases lt_or_gt_of_ne ((inj j).ne (show (2 : UFive.X) ≠ 3 by decide)) with j3|j3
    · have ne : i ≠ j := by rintro rfl; exact i1.not_ge j1.le
      rw [good g i j 0 3 ⟨i0,i3⟩ ⟨j0,j3⟩,if_neg ne,zero_mul,zero_mul]
    rcases lt_or_gt_of_ne ((inj k).ne (show (1 : UFive.X) ≠ 2 by decide)) with k1|k1
    · have ne : k ≠ l := by rintro rfl; exact k3.not_ge l3.le
      rw [good g k l 1 4 ⟨k1,k4⟩ ⟨l1,l4⟩,if_neg ne,mul_zero]
    by_cases e : j = k
    · subst k
      have ne : i ≠ j := by rintro rfl; exact i1.not_ge j1.le
      rw [good g i j 0 4 ⟨i0,i4⟩ ⟨j0,k4⟩,if_neg ne,zero_mul,zero_mul]
    rw [good g j k 3 1 ⟨j3,j1⟩ ⟨k3,k1⟩,if_neg e,mul_zero,zero_mul]
  have diag (i : ι) (hi : i ∈ C) : through (p' i) 0 3 := ⟨(c i hi).1,(c i hi).2.2.1⟩
  have bound := three_set_rank A B C M
    (fun i hi j hj => good g i j 0 1 (a _ hi) (a _ hj))
    (fun i hi j hj => good g i j 3 4 (b _ hi) (b _ hj))
    (fun i hi j hj => good g i j 0 3 (diag _ hi) (diag _ hj)) z
  omega

end URGap

open UBound

theorem ulam_triple_rank_gap {K : Type} [Field K] {n k : ℕ} (hn : 5 ≤ n)
    (M : Matrix (Word n × Fin k) (Word n × Fin k) K)
    (fit : ∀ a b, 3 ≤ ulam_lcs n a.1 b.1 → M a b = if a = b then 1 else 0) :
    11 * (n.factorial * k) ≤ 60 * M.rank := by
  obtain ⟨p,hp⟩ := UTheta.five n hn
  have h := URGap.gap (fun a : Word n × Fin k => p a.1) M
    (fun g i j x y a b => fit i j (hp _ _ (g x) (g 2) (g y) a b))
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,Fintype.card_fin] at h
  exact h
