import AFTD.Prelude

/-!
# kneser_overlap_tail_strict

Topic: combinatorics   Node: d6b755e25270

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two opposite changes on a constant threshold component. The rank restriction was tested in experiment 94471.

On two finite sets put indices u and v between zero and q. Give each element of index i weight C(q,i). Suppose every upper tail of the second weighted distribution dominates the first, with a strict inequality at one positive threshold. Then its total remains strictly larger when replacing every weight by C(q,i−1), interpreted as zero at index zero.
-/

open Finset in
theorem kneser_overlap_tail_strict {α : Type*} {q : ℕ} (S T : Finset α)
    (u v : α → ℕ) (us : ∀ x ∈ S, u x ≤ q) (vt : ∀ y ∈ T, v y ≤ q)
    (tails : ∀ j, (∑ x ∈ S, if j ≤ u x then q.choose (u x) else 0) ≤
                   ∑ y ∈ T, if j ≤ v y then q.choose (v y) else 0)
    (one : ∃ j, 0 < j ∧ (∑ x ∈ S, if j ≤ u x then q.choose (u x) else 0) <
                   ∑ y ∈ T, if j ≤ v y then q.choose (v y) else 0) :
    (∑ x ∈ S, if 0 < u x then q.choose (u x-1) else 0) <
      ∑ y ∈ T, if 0 < v y then q.choose (v y-1) else 0 := by
  let f (j : ℕ) : ℝ := j / ((q : ℝ)+1-j)
  have pos (j : ℕ) (hj : j < q) : 0 < f (j+1) - f j := by
    have hj' : (j : ℝ)+1 ≤ q := by exact_mod_cast hj
    apply sub_pos.mpr
    unfold f
    push_cast
    apply (div_lt_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have iden (i : ℕ) (hi : i ≤ q) :
      (if 0 < i then (q.choose (i-1) : ℝ) else 0) = f i * q.choose i := by
    cases i with
    | zero => simp [f]
    | succ i =>
      have hc := Nat.choose_succ_right_eq q i
      have e : (q.choose (i+1) : ℝ) * (i+1 : ℝ) = q.choose i * ((q : ℝ)-i) := by
        simpa only [Nat.cast_mul,Nat.cast_sub (by omega : i ≤ q),Nat.cast_add,Nat.cast_one]
          using congrArg (fun z : ℕ => (z : ℝ)) hc
      have h : (i : ℝ)+1 ≤ q := by exact_mod_cast hi
      rw [if_pos (by omega),Nat.succ_sub_one]
      unfold f
      push_cast
      rw [div_mul_eq_mul_div,eq_div_iff (by linarith)]
      nlinarith
  have layer (D : Finset α) (w : α → ℕ) (hw : ∀ x ∈ D, w x ≤ q) :
      ((∑ x ∈ D, if 0 < w x then q.choose (w x-1) else 0 : ℕ) : ℝ) =
        ∑ j ∈ range q, (f (j+1) - f j) *
          ((∑ x ∈ D, if j+1 ≤ w x then q.choose (w x) else 0 : ℕ) : ℝ) := by
    simp only [Nat.cast_sum,mul_sum]
    rw [sum_comm (s := range q)]
    apply sum_congr rfl
    intro x hx
    simp only [Nat.cast_ite,Nat.cast_zero,mul_ite,mul_zero]
    rw [iden _ (hw x hx),← sum_filter,← sum_mul]
    have e : (range q).filter (fun j => j+1 ≤ w x) = range (w x) := by
      ext i
      simp only [mem_filter,mem_range]
      have := hw x hx
      omega
    rw [e,sum_range_sub]
    simp [f]
  obtain ⟨j,hj,m⟩ := one
  have le : j ≤ q := by
    by_contra! h
    have none (y) (hy : y ∈ T) : (if j ≤ v y then q.choose (v y) else 0) = 0 :=
      if_neg (by have := vt y hy; omega)
    rw [sum_eq_zero none] at m
    omega
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [layer _ _ us,layer _ _ vt]
  apply sum_lt_sum
  · intro i hi
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast tails (i+1)) (pos i (mem_range.mp hi)).le
  refine ⟨j-1,mem_range.mpr (by omega),?_⟩
  apply mul_lt_mul_of_pos_left _ (pos _ (by omega))
  rw [Nat.sub_add_cancel hj]
  exact_mod_cast m
