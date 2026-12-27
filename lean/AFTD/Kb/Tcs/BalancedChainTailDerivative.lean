import AFTD.Prelude

/-!
# balanced_chain_tail_derivative

Topic: combinatorics   Node: 85066002dfb9

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

Along an affine motion with velocities d of independent site probabilities, when no site probability v is zero the derivative of the upper tail at m equals the sum over m-sets S of the product weight of S times the sum of d/v on S.
-/

open Finset in
set_option maxHeartbeats 1600000 in
theorem balanced_chain_pivotal_sum {α : Type} [Fintype α] [DecidableEq α]
    (m : ℕ) (i : α) (F : Finset α → ℝ) (same : ∀ S, F (insert i S) = F S) :
    (∑ S ∈ univ.filter (fun S : Finset α => m ≤ S.card), if i ∈ S then F S else -F S) =
      ∑ S ∈ univ.filter (fun S : Finset α => S.card = m), if i ∈ S then F S else 0 := by
  let X := univ.filter (fun S : Finset α => m ≤ S.card ∧ i ∉ S)
  let Y := univ.filter (fun S : Finset α => m < S.card ∧ i ∈ S)
  have pair : (∑ S ∈ X, F S) = ∑ S ∈ Y, F S := by
    refine sum_bij (fun S _ => insert i S) ?_ ?_ ?_ (fun S _ => (same S).symm)
    · intro S hS
      obtain ⟨h,hi⟩ := (mem_filter.mp hS).2
      refine mem_filter.mpr ⟨mem_univ _,?_,mem_insert_self _ _⟩
      rw [card_insert_of_notMem hi]
      omega
    · intro S hS T hT e
      have he := congrArg (fun U : Finset α => U.erase i) e
      simpa only [erase_insert ((mem_filter.mp hS).2.2),
        erase_insert ((mem_filter.mp hT).2.2)] using he
    · intro T hT
      obtain ⟨h,hi⟩ := (mem_filter.mp hT).2
      refine ⟨T.erase i,mem_filter.mpr ⟨mem_univ _,?_,notMem_erase _ _⟩,insert_erase hi⟩
      rw [card_erase_of_mem hi]
      omega
  calc
    _ = (∑ S ∈ univ.filter (fun S : Finset α => S.card = m), if i ∈ S then F S else 0) +
        ((∑ S ∈ Y, F S) - (∑ S ∈ X, F S)) := by
      simp only [X,Y,sum_filter,← sum_sub_distrib,← sum_add_distrib]
      refine sum_congr rfl ?_
      intro S _
      by_cases hi : i ∈ S
      · rcases lt_trichotomy S.card m with h|h|h
        · simp [hi,h.ne,not_le.mpr h,not_lt.mpr h.le]
        · simp [hi,h]
        · simp [hi,h.ne',h,h.le]
      · by_cases h : m ≤ S.card <;> simp [hi,h]
    _ = _ := by rw [pair,sub_self,add_zero]

open Finset in
set_option maxHeartbeats 2000000 in
theorem balanced_chain_tail_derivative {α : Type} [Fintype α] [DecidableEq α]
    (m : ℕ) (p d : α → ℝ) (s : ℝ) (ne : ∀ i, p i+s*d i ≠ 0) :
    let v := fun t i => p i+t*d i
    let mass := fun t (S : Finset α) => ∏ i, if i ∈ S then v t i else 1-v t i
    HasDerivAt (fun t => ∑ S ∈ univ.filter (fun S : Finset α => m ≤ S.card), mass t S)
      (∑ S ∈ univ.filter (fun S : Finset α => S.card = m),
        mass s S * ∑ i ∈ S, d i / v s i) s := by
  intro v mass
  let u := fun (S : Finset α) i t => if i ∈ S then v t i else 1-v t i
  let w := fun (S : Finset α) i => if i ∈ S then d i else -d i
  let F := fun i S => (∏ j ∈ univ.erase i, u S j s) * d i
  let T := univ.filter (fun S : Finset α => m ≤ S.card)
  let P := univ.filter (fun S : Finset α => S.card = m)
  have diff (S : Finset α) (i : α) : HasDerivAt (u S i) (w S i) s := by
    have e : HasDerivAt (fun t => p i+t*d i) (d i) s := by
      simpa using ((hasDerivAt_id' s).mul_const (d i)).const_add (p i)
    by_cases h : i ∈ S
    · simpa [u,v,w,h] using e
    simpa [u,v,w,h] using e.const_sub 1
  have part (S) : HasDerivAt (fun t => mass t S)
      (∑ i, if i ∈ S then F i S else -F i S) s := by
    have a := HasDerivAt.fun_finsetProd (u := univ) (f := u S) (f' := w S)
      (fun i _ => diff S i)
    have eq : (∑ i, (∏ j ∈ univ.erase i, u S j s) • w S i) =
        ∑ i, if i ∈ S then F i S else -F i S := by
      apply sum_congr rfl
      intro i _
      by_cases h : i ∈ S <;> simp [w,F,h]
    rw [eq] at a
    exact a
  have piv (i : α) : ∀ S, F i (insert i S) = F i S := by
    intro S
    unfold F
    congr 1
    apply prod_congr rfl
    intro j hj
    simp [u,(mem_erase.mp hj).1]
  have val (S : Finset α) : (∑ i, if i ∈ S then F i S else 0) =
      mass s S * ∑ i ∈ S, d i / v s i := by
    rw [← sum_filter,show univ.filter (fun i => i ∈ S) = S by ext; simp,mul_sum]
    apply sum_congr rfl
    intro i hi
    have eq : mass s S = (∏ j ∈ univ.erase i, u S j s) * v s i := by
      have hh := prod_erase_mul univ (fun j => u S j s) (mem_univ i)
      rw [show u S i s = v s i by simp [u,hi]] at hh
      exact hh.symm
    rw [eq,mul_assoc,mul_div_cancel₀ _ (show v s i ≠ 0 from ne i)]
  have h := HasDerivAt.fun_sum (u := T) (A := fun S t => mass t S)
    (A' := fun S => ∑ i, if i ∈ S then F i S else -F i S) (fun S _ => part S)
  have e : (∑ S ∈ T, ∑ i, if i ∈ S then F i S else -F i S) =
      ∑ S ∈ P, mass s S * ∑ i ∈ S, d i / v s i := by
    rw [sum_comm]
    calc
      _ = ∑ i, ∑ S ∈ P, if i ∈ S then F i S else 0 :=
        sum_congr rfl fun i _ => balanced_chain_pivotal_sum m i (F i) (piv i)
      _ = _ := by rw [sum_comm]; exact sum_congr rfl (fun S _ => val S)
  rw [e] at h
  exact h
