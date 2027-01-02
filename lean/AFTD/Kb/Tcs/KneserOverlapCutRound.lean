import AFTD.Prelude

/-!
# kneser_overlap_cut_round

Topic: combinatorics   Node: d07aeb818e1c

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

Round cut thresholds u,b at a trace without and with one shared bit and v,d at the opposite trace. On a rank j of the enlarged tail, the mean number of failures of the cut and its dual equals the weighted mean of the two old fees. Give the first moment bound, the unit-fee upper tail and the only events that can increase the fee.
-/

open Finset in
theorem kneser_overlap_cut_round {N j u b v d : ℕ}
    (hj : j ≤ N) (hu : b ≤ u) (hu' : u ≤ b+1) (hv : d ≤ v) (hv' : v ≤ d+1)
    (rev : ℕ → Bool) :
    let idx (l t : ℕ) := if rev l then N-1-t else t
    let step (l r t : ℕ) := if l = r ∧ idx l t < l then l+1 else l
    let a := (if j < u then 1 else 0) + (if j+d < N then 1 else 0)
    let a₁ := (if j ≤ b then 1 else 0) + (if j+v ≤ N then 1 else 0)
    let x (t : ℕ) := (if j < step u b t then 1 else 0) +
      (if j+step v d t ≤ N then 1 else 0)
    (∑ t ∈ range N, x t) = (N-j)*a + j*a₁ ∧
    (∑ t ∈ range N, x t) ≤ N*a + j*(2-a) ∧
    (a = 1 → ((range N).filter fun t => 1 < x t).card ≤ j) ∧
    ∀ t, a ≤ x t ∧ x t ≤ 2 ∧ (a < x t →
      (j = u ∧ u = b ∧ idx u t < u) ∨ (j+v = N ∧ v = d ∧ v ≤ idx v t)) := by
  intro idx step a a₁ x
  have low (l r : ℕ) (hr : r ≤ N) :
      ((range N).filter (fun t => idx l t < r)).card = r := by
    cases e : rev l
    · have eq : (range N).filter (fun t => idx l t < r) = range r := by
        ext t
        simp [idx,e]
        omega
      rw [eq, card_range]
    · have eq : (range N).filter (fun t => idx l t < r) = Ico (N-r) N := by
        ext t
        simp [idx,e]
        omega
      rw [eq,Nat.card_Ico]
      omega
  have high :
      ((range N).filter (fun t => N-j ≤ idx v t)).card = j := by
    have e := card_filter_add_card_filter_not (s := range N) (fun t => idx v t < N-j)
    rw [low _ _ (by omega), card_range] at e
    simp only [not_lt] at e
    omega
  have eq : (∑ t ∈ range N, x t) = (N-j)*a + j*a₁ := by
    have left : (∑ t ∈ range N, if j < step u b t then 1 else 0) =
        (N-j)*(if j < u then 1 else 0) + j*(if j ≤ b then 1 else 0) := by
      by_cases h : j = u ∧ u = b
      · have rel : ∀ t, j < step u b t ↔ idx u t < j := by
          intro t
          unfold step
          split_ifs <;> omega
        simp only [rel, if_neg (show ¬ j < u by omega), if_pos (show j ≤ b by omega),
          mul_zero,mul_one,zero_add,← sum_filter,sum_const,smul_eq_mul]
        simpa using low u j hj
      have rel : ∀ t, j < step u b t ↔ j < u := by
        intro t
        unfold step
        split_ifs <;> omega
      simp only [rel,sum_const,card_range,smul_eq_mul]
      split_ifs <;> simp <;> omega
    have right : (∑ t ∈ range N, if j+step v d t ≤ N then 1 else 0) =
        (N-j)*(if j+d < N then 1 else 0) + j*(if j+v ≤ N then 1 else 0) := by
      by_cases h : j+v = N ∧ v = d
      · have rel : ∀ t, j+step v d t ≤ N ↔ N-j ≤ idx v t := by
          intro t
          unfold step
          split_ifs <;> omega
        simp only [rel, if_neg (show ¬ j+d < N by omega), if_pos (show j+v ≤ N by omega),
          mul_zero,mul_one,zero_add,← sum_filter,sum_const,smul_eq_mul]
        simpa using high
      have rel : ∀ t, j+step v d t ≤ N ↔ j+d < N := by
        intro t
        unfold step
        split_ifs <;> omega
      simp only [rel,sum_const,card_range,smul_eq_mul]
      split_ifs <;> simp <;> omega
    unfold x a a₁
    rw [sum_add_distrib,left,right,mul_add,mul_add j]
    omega
  have cap : a ≤ 2 ∧ a₁ ≤ 2 := by unfold a a₁; split_ifs <;> omega
  have tot : (∑ t ∈ range N, x t) ≤ N*a + j*(2-a) := by
    rw [eq,Nat.mul_sub, Nat.sub_mul]
    have e1 := Nat.mul_le_mul_left j cap.1
    have e2 := Nat.mul_le_mul_right a hj
    have e3 := Nat.mul_le_mul_left j cap.2
    omega
  have point : ∀ t, a ≤ x t ∧ x t ≤ 2 ∧ (a < x t →
      (j = u ∧ u = b ∧ idx u t < u) ∨ (j+v = N ∧ v = d ∧ v ≤ idx v t)) := by
    intro t
    unfold x a step
    split_ifs <;> omega
  refine ⟨eq,tot,?_,point⟩
  intro one
  have h : (∑ t ∈ range N, (1 + if 1 < x t then 1 else 0)) ≤ ∑ t ∈ range N, x t := by
    refine sum_le_sum fun t _ => ?_
    have := (point t).1
    split_ifs <;> omega
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,← sum_filter,sum_const,
    smul_eq_mul,mul_one,mul_one] at h
  rw [one] at tot
  norm_num at tot
  omega
