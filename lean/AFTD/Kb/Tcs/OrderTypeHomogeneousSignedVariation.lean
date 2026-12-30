import AFTD.Prelude
import AFTD.Kb.Tcs.OrderTypeHomogeneousNoAlternation
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# order_type_homogeneous_signed_variation

Topic: combinatorics   Node: 4e8e426a15c3

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Signed closing edge in the seven-color phase comparison.

For a nonvanishing affine test on a nonempty homogeneous sequence count sign changes along the sequence, then compare the final sign with the initial one multiplied by the parity sign of the dimension. The resulting total is at most the dimension.
-/

set_option maxHeartbeats 2600000
open Classical

/-- For a nonvanishing affine test on a nonempty homogeneous sequence count sign changes along the sequence, then compare the final sign with the initial one multiplied by the parity sign of the dimension. The resulting total is at most the dimension. -/
theorem order_type_homogeneous_signed_variation {d n : ℕ}
    (p : Fin (n+1) → Fin d → ℝ) (hp : is_order_type_homogeneous d (n+1) p)
    (L : (Fin d → ℝ) →L[ℝ] ℝ) (b : ℝ) (hne : ∀ j, L (p j) ≠ b) :
    let P (j) := b < L (p j)
    (∑ i : Fin n, if P i.castSucc ↔ P i.succ then 0 else 1) +
      (if P (Fin.last n) ↔ (P 0 ↔ d % 2 = 0) then 0 else 1) ≤ d := by
  intro P
  let v (i : Fin n) : ℕ := if P i.castSucc ↔ P i.succ then 0 else 1
  let V (k : Fin (n+1)) := ∑ i : Fin n, if i.val < k.val then v i else 0
  have zero : V 0 = 0 := by simp [V]
  have step (i : Fin n) : V i.succ = V i.castSucc + v i := by
    have h : (∑ j : Fin n, if j = i then v i else 0) = v i := by simp
    unfold V
    rw [← h,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : j = i
    · subst j; simp
    · simp only [Fin.val_succ,Fin.val_castSucc,if_neg e,add_zero]
      have hij : j.val ≠ i.val := fun h => e (Fin.ext h)
      split_ifs <;> first | rfl | omega
  have mono : Monotone V := by
    intro i j hij
    apply Finset.sum_le_sum
    intro a _
    by_cases h : a.val < i.val
    · rw [if_pos h,if_pos (lt_of_lt_of_le h (show i.val ≤ j.val from hij))]
    · rw [if_neg h]; exact Nat.zero_le _
  have prop (k : Fin (n+1)) :
      (P k ↔ (P 0 ↔ V k % 2 = 0)) ∧ ∀ t : ℕ, t ≤ V k → ∃ j, V j = t := by
    induction k using Fin.induction with
    | zero =>
      rw [zero]
      exact ⟨by simp,fun t ht => ⟨0, zero.trans (Nat.eq_zero_of_le_zero ht).symm⟩⟩
    | succ i ih =>
      rw [step]
      constructor
      · have hi := ih.1
        unfold v
        split_ifs with h
        · simp only [add_zero]; exact h.symm.trans hi
        · have parity : (V i.castSucc + 1) % 2 = 0 ↔ ¬V i.castSucc % 2 = 0 := by omega
          rw [parity]
          tauto
      · intro t ht
        by_cases hl : t ≤ V i.castSucc
        · exact ih.2 t hl
        · have hv : v i ≤ 1 := by unfold v; split <;> decide
          exact ⟨i.succ,by rw [step]; omega⟩
  have total : V (Fin.last n) = ∑ i, v i := by
    apply Finset.sum_congr rfl
    intro i _
    exact if_pos (show i.val < (Fin.last n).val from i.isLt)
  have bound : V (Fin.last n) ≤ d := by
    by_contra! h
    have hx (j : Fin (d+2)) : ∃ i, V i = j.val :=
      (prop (Fin.last n)).2 j.val (by omega)
    choose f hf using hx
    have hs : StrictMono f := by
      intro i j hij
      by_contra! hji
      have hv := mono hji
      rw [hf,hf] at hv
      exact (show i.val < j.val from hij).not_ge hv
    by_cases h0 : P 0
    · apply order_type_homogeneous_no_alternation p hp (-L) (-b)
      refine ⟨OrderEmbedding.ofStrictMono f hs, fun j => ?_⟩
      change -b < (-L) (p (f j)) ↔ j.val % 2 = 1
      change -b < -(L (p (f j))) ↔ j.val % 2 = 1
      rw [neg_lt_neg_iff]
      have hi := (prop (f j)).1
      rw [hf,iff_true_intro h0,true_iff] at hi
      have neg : L (p (f j)) < b ↔ ¬ P (f j) :=
        ⟨fun h => not_lt.mpr h.le,fun h => lt_of_le_of_ne (not_lt.mp h) (hne _)⟩
      rw [neg,hi]
      omega
    · apply order_type_homogeneous_no_alternation p hp L b
      refine ⟨OrderEmbedding.ofStrictMono f hs, fun j => ?_⟩
      change P (f j) ↔ j.val % 2 = 1
      rw [(prop (f j)).1,hf,iff_false_intro h0,false_iff]
      omega
  change (∑ i, v i) + _ ≤ d
  rw [← total]
  rcases bound.eq_or_lt with h|h
  · have endp := (prop (Fin.last n)).1
    rw [h] at endp ⊢
    rw [if_pos endp, add_zero]
  · split <;> omega
