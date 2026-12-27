import AFTD.Prelude

/-!
# ejr_window_block_cost

Topic: social_choice   Node: d1c2575b0b7d

Provenance: helper lemma. OP-22, arXiv:2007.01795, open question 2. Greedy cohesive groups for one size and the adjacent pair result arXiv:2302.01989, Proposition 8, motivate using nested cores at several sizes.

For a group of size g with positive demand l below t and l n at most g t, allocate l seats when l n is at most g k and l minus one otherwise. Suppose k is at most t, with t at most k plus two or (t minus k) times l at most t. The allocation costs at most g k divided by n for groups of size at most n divided by two or when (t minus k) times l is at most t. In all other cases the excess is strictly less than one seat. Here n and t are positive.
-/

theorem ejr_window_block_cost {n k t l g : ℕ}
    (hn : 0 < n) (ht : 0 < t) (lo : k ≤ t)
    (within : t ≤ k+2 ∨ (t-k)*l ≤ t) (hl : 1 ≤ l)
    (co : l*n ≤ g*t) (hlT : l < t) :
    (if l*n ≤ g*k then l else l-1)*n +
      (if 2*g ≤ n ∨ (t-k)*l ≤ t then 0 else 1) ≤
    g*k + (if 2*g ≤ n ∨ (t-k)*l ≤ t then 0 else n) := by
  by_cases full : l*n ≤ g*k
  · rw [if_pos full]
    split_ifs <;> omega
  rw [if_neg full]
  have drop : (l-1)*n+n = l*n := by
    calc
      _ = (l-1+1)*n := (Nat.succ_mul _ _).symm
      _ = _ := by rw [Nat.sub_add_cancel hl]
  have loss : l*n*t ≤ g*k*t + (t-k)*l*n := by
    calc
      _ = l*n*(k+(t-k)) := by rw [Nat.add_sub_of_le lo]
      _ = l*n*k + (t-k)*l*n := by ring
      _ ≤ g*t*k + (t-k)*l*n := Nat.add_le_add_right (Nat.mul_le_mul_right k co) _
      _ = _ := by ring
  by_cases small : 2*g ≤ n ∨ (t-k)*l ≤ t
  · rw [if_pos small, if_pos small]
    by_cases thin : (t-k)*l ≤ t
    · have e : (t-k)*l*n ≤ n*t := (Nat.mul_le_mul_right n thin).trans_eq (Nat.mul_comm t n)
      have v : l*n*t ≤ (g*k+n)*t := by
        rw [Nat.add_mul]
        exact loss.trans (Nat.add_le_add_left e _)
      have := Nat.le_of_mul_le_mul_right v ht
      omega
    · have two := within.resolve_right thin
      have half := small.resolve_right thin
      have v := Nat.mul_le_mul_left g two
      rw [Nat.mul_add, Nat.mul_two] at v
      omega
  rw [if_neg small, if_neg small]
  have two : t-k ≤ 2 := by
    have h := within.resolve_right (fun e => small (Or.inr e))
    omega
  have strict : (t-k)*l < 2*t :=
    (Nat.mul_le_mul_right l two).trans_lt (Nat.mul_lt_mul_of_pos_left hlT (by decide))
  have e : (t-k)*l*n < (2*n)*t := by
    calc
      _ < (2*t)*n := Nat.mul_lt_mul_of_pos_right strict hn
      _ = _ := by ring
  have v : l*n*t < (g*k+2*n)*t := by
    rw [Nat.add_mul]
    exact loss.trans_lt (Nat.add_lt_add_left e _)
  have := Nat.lt_of_mul_lt_mul_right v
  omega
