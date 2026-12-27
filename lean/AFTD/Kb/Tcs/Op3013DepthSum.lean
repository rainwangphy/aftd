import AFTD.Prelude

/-!
# op_3013_depth_sum

Topic: automata   Node: 1f22872629e5

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §5. Arithmetic for summing the discounted costs of the narrow lattices in the dyadic bands.

For m the integer binary logarithm of M, the sum over b from zero to m of M divided with flooring by 2 to the power 2(1+⌊log₂(1+min(b,m−b))⌋) is at most 10M.
-/

theorem op_3013_depth_sum (M m : ℕ) (lm : m=Nat.log 2 M) :
    (∑ b ∈ Finset.range (m+1), M/2^(2*(Nat.log 2 (min b (m-b)+1)+1))) ≤ 10*M := by
  let f (b : ℕ) := M/2^(2*(Nat.log 2 (b+1)+1))
  have step (b : ℕ) : f b + M/(b+1+1) ≤ M/(b+1) := by
    have l := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (b+1)
    have big : (b+1)*(b+1+1) ≤ (2:ℕ)^(2*(Nat.log 2 (b+1)+1)) := by
      rw [Nat.mul_comm 2 (Nat.log 2 (b+1)+1),pow_mul,pow_two]
      exact Nat.mul_le_mul l.le (by omega)
    have h : f b*(b+1) ≤ M/(b+1+1) := by
      apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ big).trans (Nat.div_mul_le_self M _)
    have rem := Nat.div_mul_le_self M (b+1+1)
    rw [Nat.mul_succ] at rem
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
    rw [Nat.add_mul, Nat.add_comm]
    exact le_trans (Nat.add_le_add_left h _) rem
  have prefixSum (N : ℕ) : (∑ b ∈ Finset.range N, f b) + M/(N+1) ≤ M := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h := step N
      omega
  change (∑ b ∈ Finset.range (m+1), f (min b (m-b))) ≤ 10*M
  calc
    _ ≤ ∑ b ∈ Finset.range (m+1), (f b + f (m-b)) := by
      refine Finset.sum_le_sum ?_
      intro b _
      rcases le_total b (m-b) with h|h
      · rw [min_eq_left h]
        omega
      rw [min_eq_right h]
      omega
    _ ≤ 10*M := by
      rw [Finset.sum_add_distrib]
      have rev : (∑ b ∈ Finset.range (m+1), f (m-b)) =
          ∑ b ∈ Finset.range (m+1), f b := Finset.sum_range_reflect f (m+1)
      rw [rev]
      have h := (Nat.le_add_right _ _).trans (prefixSum (m+1))
      omega
