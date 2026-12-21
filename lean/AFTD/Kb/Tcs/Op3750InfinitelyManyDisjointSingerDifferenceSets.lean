import AFTD.Prelude
import AFTD.Kb.Tcs.CyclicFiveDisjointFamily
import AFTD.Kb.Tcs.IsDifferenceSet

/-!
# op_3750_infinitely_many_disjoint_singer_difference_sets

Topic: combinatorics   Node: 6961ff6f3b0d

Provenance: formalization of a published result. Source: arXiv:2612.23273 Question 3

For every integer r ≥ 3, there exist infinitely many prime powers q such that ZMod (q^2 + q + 1) contains r pairwise disjoint Singer difference sets with parameters (q^2 + q + 1, q + 1, 1).
-/

/-- Open problem OP-3750: for every r ≥ 3, there are infinitely many prime powers q admitting r pairwise disjoint Singer difference sets in ZMod (q^2 + q + 1). -/
theorem op_3750_infinitely_many_disjoint_singer_difference_sets
    (r : ℕ) (hr : 3 ≤ r) :
    {q : ℕ | IsPrimePow q ∧
      ∃ D : Fin r → Finset (ZMod (q ^ 2 + q + 1)),
        (∀ i, is_difference_set (D i) (q ^ 2 + q + 1) (q + 1) 1) ∧
        Pairwise (fun i j => Disjoint (D i) (D j))}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  let n := b+r
  have hs : 2^(r-1) < 3^(n+1) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0<2) (by omega : r-1 ≤ n+1))
      (Nat.pow_lt_pow_left (by decide : 2<3) (by omega))
  refine ⟨5^(3^n),⟨(show Nat.Prime 5 by decide).isPrimePow.pow (by positivity : 3^n≠0),
    cyclic_five_disjoint_family rfl hs⟩,?_⟩
  exact lt_trans (lt_trans (by omega : b < n) (Nat.lt_pow_self (by decide : 1<3)))
    (Nat.lt_pow_self (by decide : 1<5))
