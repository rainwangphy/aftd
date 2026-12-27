import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousSwitch
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# condorcet_oblivious_switch_table

Topic: social_choice   Node: 3bb0ac7c05cc

Provenance: original. Related work: IN-2930, OP-4157. The independent sampling argument in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666 motivates this separate question on fixed recipes. See state/campaigns/condorcet_oblivious_sampling_ceiling/ordered.md for the conditional rank model and experiments 83483 and 83610. The claim concerns inequalities for rank distributions, without deterministic realization.

For positive real t,h with 4t³=1 and h≤1/100 there exist two real tables A,B on Fin 3 times Fin 4, with all entries in [0,1] and every row nondecreasing. For each column the sums of A and B with row weights 1,2,2 are equal. For each column i and rows j,k, either A(j,i)≤A(k,i) and B(j,i)≤B(k,i), or A(k,i)≤A(j,i) and B(k,i)≤B(j,i). Ties may occur in one table alone. Row zero is strictly below row two in column zero and strictly above row two in column three in both tables. For any real table H of the same shape with nondecreasing rows and any real vector d on Fin 3, assume the column sums with weights 1,2,2 of H equal those of A, H j i≤d(j) + A(j,i)·(B(j,i))³ at all entries, H 0 0≤H 2 0 and H 2 3≤H 0 3. Then (d 0+2d 1+2d 2)/5 is strictly larger than 3t/4+h²/10.
-/

open Finset
set_option maxHeartbeats 3200000

theorem condorcet_oblivious_switch_table
    (t h : ℝ) (ht : 0 < t) (hc : 4*t^3 = 1) (hh : 0 < h) (hs : h ≤ 1/100) :
    ∃ A B : Fin 3 → Fin 4 → ℝ,
      (∀ j, Monotone (A j) ∧ Monotone (B j)) ∧
      (∀ j i, 0 ≤ A j i ∧ A j i ≤ 1 ∧ 0 ≤ B j i ∧ B j i ≤ 1) ∧
      (∀ i, A 0 i + 2*A 1 i + 2*A 2 i = B 0 i + 2*B 1 i + 2*B 2 i) ∧
      (∀ i j k, (A j i ≤ A k i ∧ B j i ≤ B k i) ∨
        (A k i ≤ A j i ∧ B k i ≤ B j i)) ∧
      (A 0 0 < A 2 0 ∧ B 0 0 < B 2 0 ∧ A 2 3 < A 0 3 ∧ B 2 3 < B 0 3) ∧
      ∀ (H : Fin 3 → Fin 4 → ℝ) (d : Fin 3 → ℝ),
        (∀ j, Monotone (H j)) →
        (∀ i, H 0 i + 2*H 1 i + 2*H 2 i = A 0 i + 2*A 1 i + 2*A 2 i) →
        (∀ j i, H j i ≤ d j + A j i*(B j i)^3) →
        H 0 0 ≤ H 2 0 → H 2 3 ≤ H 0 3 →
        3*t/4+h^2/10 < (d 0+2*d 1+2*d 2)/5 := by
  let A : Fin 3 → Fin 4 → ℝ := ![
    ![t-4*h-h^2,t-4*h,t-4*h,t+8*h+h^2],
    ![t+6*h,t+8*h,t+23*h+h^2,t+23*h+h^2],
    ![t-4*h,t+8*h,t+8*h,t+8*h]]
  let B : Fin 3 → Fin 4 → ℝ := ![
    ![t-h^2,t,t+2*h,t+14*h+h^2],
    ![t,t,t+14*h+h^2,t+14*h+h^2],
    ![t,t+14*h,t+14*h,t+14*h]]
  have small : h^2 ≤ h/100 := by nlinarith
  have big : 0 < h^2 := by positivity
  have half : 1/2 < t := by
    by_contra! q
    nlinarith only [hc,mul_nonneg (sub_nonneg.mpr q)
      (show 0 ≤ t^2+t/2+1/4 by positivity)]
  have tight : t < 2/3 := by
    by_contra! q
    nlinarith only [hc,mul_nonneg (sub_nonneg.mpr q)
      (show 0 ≤ t^2+2*t/3+4/9 by positivity)]
  refine ⟨A,B,?_,?_,?_,?_,?_,?_⟩
  · intro j
    constructor <;> apply Fin.monotone_iff_le_succ.mpr <;> intro i <;>
      fin_cases j <;> fin_cases i <;> simp [A,B,Matrix.cons_val_two,Matrix.cons_val_three] <;> linarith
  · intro j i
    fin_cases j <;> fin_cases i <;> simp [A,B,Matrix.cons_val_two,Matrix.cons_val_three] <;>
      repeat' first | constructor | linarith
  · intro i
    fin_cases i <;> simp [A,B,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [A,B,Matrix.cons_val_two,Matrix.cons_val_three] <;>
      first | (left; constructor <;> linarith) | (right; constructor <;> linarith) |
        (left; linarith) | (right; linarith)
  · simp [A,B,Matrix.cons_val_two,Matrix.cons_val_three]
    repeat' first | constructor | linarith
  · intro H d m e cost f l
    apply condorcet_oblivious_switch t h ht hc hh (H 0) (H 1) (H 2)
      (d 0) (d 1) (d 2) (m 1) (m 2) f l
    · rw [e]
      simp [A,Matrix.cons_val_two]
      ring
    · rw [e]
      simp [A,Matrix.cons_val_two]
      ring
    · rw [e]
      simp [A,Matrix.cons_val_two]
      ring
    · rw [e]
      simp [A,Matrix.cons_val_two,Matrix.cons_val_three]
      ring
    · exact cost 1 0
    · exact cost 2 0
    · exact cost 0 1
    · exact cost 1 1
    · exact cost 0 2
