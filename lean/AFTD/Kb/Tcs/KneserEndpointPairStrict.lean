import AFTD.Prelude

/-!
# kneser_endpoint_pair_strict

Topic: combinatorics   Node: 00a217518f10

Provenance: helper lemma. Helper for OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. General tail section reduction.

Take 1 ≤ h ≤ j, s ≥ 2 and j+h+s=m+1. Status 0,1,2 has old cost g(i) equal to binomial(m,i), binomial(m−1,i), zero respectively. Given statuses a,c at j,h where a full status forces the opposite empty, let x,y be m new costs each bounded by its corresponding binomial on m+1 points. If a=0, the mean of y is at most g(h) plus binomial(m,h−1). If a=2, at most j entries of x are positive. A star at either rank i has at most i−1 costs above binomial(m,i), and with two stars these exceptions never coincide. Then the mean pointwise minimum is strictly smaller than the sum of the old costs.
-/

open Finset in
theorem kneser_endpoint_pair_strict {m j h s : ℕ}
    (hs : 2 ≤ s) (hh : 1 ≤ h) (hj : h ≤ j) (he : j+h+s = m+1)
    (a b : Fin 3) (x y : ℕ → ℕ)
    (compat : (a = 2 → b = 0) ∧ (b = 2 → a = 0))
    (cap : ∀ t ∈ range m, x t ≤ (m+1).choose j ∧ y t ≤ (m+1).choose h)
    (empty : a = 0 → (∑ t ∈ range m, y t) ≤ m *
      ((if b = 0 then m.choose h else if b = 1 then (m-1).choose h else 0)
        + m.choose (h-1)))
    (full : a = 2 → ((range m).filter (fun t => 0 < x t)).card ≤ j)
    (starJ : a = 1 → ((range m).filter (fun t => m.choose j < x t)).card ≤ j-1)
    (starH : b = 1 → ((range m).filter (fun t => m.choose h < y t)).card ≤ h-1)
    (apart : a = 1 → b = 1 → ∀ t ∈ range m, x t ≤ m.choose j ∨ y t ≤ m.choose h) :
    (∑ t ∈ range m, min (x t) (y t)) < m *
      ((if a = 0 then m.choose j else if a = 1 then (m-1).choose j else 0) +
       (if b = 0 then m.choose h else if b = 1 then (m-1).choose h else 0)) := by
  have bound (E : Finset ℕ) (k c d : ℕ) (hc : E.card ≤ k) (cd : c ≤ d)
      (off : ∀ t ∈ range m, t ∉ E → min (x t) (y t) ≤ c)
      (onE : ∀ t ∈ range m, t ∈ E → min (x t) (y t) ≤ d) :
      (∑ t ∈ range m, min (x t) (y t)) + k*c ≤ m*c + k*d := by
    have u : (∑ t ∈ range m, min (x t) (y t)) ≤
        ∑ t ∈ range m, (c + if t ∈ E then d-c else 0) := by
      refine sum_le_sum fun t ht => ?_
      by_cases hE : t ∈ E
      · rw [if_pos hE, Nat.add_sub_of_le cd]
        exact onE t ht hE
      · rw [if_neg hE, add_zero]
        exact off t ht hE
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← sum_filter,
      sum_const, smul_eq_mul] at u
    have small : ((range m).filter (fun t => t ∈ E)).card ≤ k := by
      have sub : (range m).filter (fun t => t ∈ E) ⊆ E := fun _ ht => (mem_filter.mp ht).2
      exact (card_le_card sub).trans hc
    have v := Nat.mul_le_mul_right (d-c) small
    have w : k*(d-c)+k*c = k*d := by rw [← Nat.mul_add, Nat.sub_add_cancel cd]
    omega
  have pos : 0 < m := by omega
  have up (r : ℕ) (hr : h ≤ r) : r ≤ m/2 → m.choose h ≤ m.choose r := by
    induction r, hr using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ r hr ih =>
      intro hhalf
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have ba : m.choose h ≤ m.choose j := by
    by_cases hm : j ≤ m/2
    · exact up j hj hm
    · rw [← Nat.choose_symm (show j ≤ m by omega)]
      exact up _ (by omega) (by omega)
  have step : j * m.choose (h-1) < h * m.choose h := by
    have e := Nat.choose_succ_right_eq m (h-1)
    rw [show h-1+1 = h by omega, show m-(h-1) = j+s by omega] at e
    rw [Nat.mul_comm h, e, Nat.mul_comm (m.choose (h-1))]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.choose_pos (by omega))
  have prev : m.choose (h-1) < m.choose h := by
    by_contra! no
    exact step.not_ge (Nat.mul_le_mul hj no)
  have scale (r : ℕ) : m * (m-1).choose r = (m-r) * m.choose r := by
    have u := Nat.choose_mul_succ_eq (m-1) r
    rw [Nat.sub_add_cancel pos] at u
    rw [Nat.mul_comm m, u, Nat.mul_comm]
  have high := Nat.choose_succ_left m h hh
  have total : (∑ t ∈ range m, min (x t) (y t)) ≤ m * (m+1).choose h := by
    have e : (∑ t ∈ range m, min (x t) (y t)) ≤ ∑ _t ∈ range m, (m+1).choose h :=
      sum_le_sum fun t ht => (min_le_right _ _).trans (cap t ht).2
    simpa only [sum_const, card_range, smul_eq_mul] using e
  by_cases ha : a = 0
  · rw [if_pos ha]
    have e : (∑ t ∈ range m, min (x t) (y t)) ≤ ∑ t ∈ range m, y t :=
      sum_le_sum fun _ _ => min_le_right _ _
    refine lt_of_le_of_lt (e.trans (empty ha)) ?_
    exact Nat.mul_lt_mul_of_pos_left (by omega) pos
  by_cases fa : a = 2
  · have hb := compat.1 fa
    have w := bound _ j 0 ((m+1).choose h) (full fa) (Nat.zero_le _)
      (fun t ht hE => (min_le_left _ _).trans
        (le_of_not_gt fun z => hE (mem_filter.mpr ⟨ht,z⟩)))
      (fun t ht _ => (min_le_right _ _).trans (cap t ht).2)
    simp only [Nat.mul_zero, add_zero, zero_add] at w
    rw [high, Nat.mul_add] at w
    have u : h*m.choose h + j*m.choose h ≤ m*m.choose h := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    simp only [if_neg ha, if_neg (show a ≠ 1 by omega), if_pos hb, zero_add]
    omega
  have sa : a = 1 := by omega
  rw [if_neg ha, if_pos sa, Nat.mul_add, scale j]
  by_cases hb : b = 1
  · rw [if_neg (show b ≠ 0 by omega), if_pos hb, scale h]
    have w := bound _ (h-1) (m.choose h) (m.choose j) (starH hb) ba
      (fun t ht hE => (min_le_right _ _).trans
        (le_of_not_gt fun z => hE (mem_filter.mpr ⟨ht,z⟩)))
      (fun t ht hE => (min_le_left _ _).trans
        ((apart sa hb t ht).resolve_right (not_le_of_gt (mem_filter.mp hE).2)))
    have e : (h-1)*m.choose h + m.choose h + (m-h)*m.choose h = m*m.choose h := by
      rw [← Nat.succ_mul, ← Nat.add_mul, show (h-1).succ+(m-h) = m by omega]
    have f : (h-1)*m.choose j + m.choose j < (m-j)*m.choose j := by
      rw [← Nat.succ_mul]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.choose_pos (by omega))
    omega
  have zb : b = 0 := by
    have nb : b ≠ 2 := fun e => ha (compat.2 e)
    omega
  rw [if_pos zb]
  have splitMul (r : ℕ) : m*r = (m-j)*r + (j-1)*r + r := by
    rw [← Nat.add_mul, ← Nat.succ_mul, show (m-j+(j-1)).succ = m by omega]
  have hbnd := Nat.mul_le_mul_right (m.choose h) (show h ≤ m-j by omega)
  rcases le_total ((m+1).choose h) (m.choose j) with le | le
  · have u := Nat.mul_le_mul_left (m-j) le
    rw [high, Nat.mul_add] at u total
    have e : (m-j)*m.choose (h-1) + j*m.choose (h-1) = m*m.choose (h-1) := by
      rw [← Nat.add_mul, show m-j+j = m by omega]
    omega
  · have w := bound _ (j-1) (m.choose j) ((m+1).choose h) (starJ sa) le
      (fun t ht hE => (min_le_left _ _).trans
        (le_of_not_gt fun z => hE (mem_filter.mpr ⟨ht,z⟩)))
      (fun t ht _ => (min_le_right _ _).trans (cap t ht).2)
    rw [high, Nat.mul_add (j-1)] at w
    rw [high] at le
    have e : (j-1)*m.choose (h-1) + m.choose (h-1) = j*m.choose (h-1) := by
      rw [← Nat.succ_mul, show (j-1).succ = j by omega]
    have u := splitMul (m.choose h)
    have v := splitMul (m.choose j)
    omega
