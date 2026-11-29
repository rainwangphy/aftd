import AFTD.Prelude
import AFTD.Kb.Tcs.GroupElementOrderSum

/-!
# op_2274_alternating_order_sum_two_tight

Topic: combinatorics   Node: 4ecc52fccd73

Provenance: formalization of a published result. Source: arXiv:2611.29409 Section 1

At n = 2, the sum of element orders of the symmetric group S_2 equals 3 times the sum of element orders of the alternating group A_2, showing that the inequality 3 * ψ(A_n) > ψ(S_n) holds with equality at n = 2.
-/

/-- At n = 2, ψ(S_2) = 3 * ψ(A_2), showing sharpness of n ≥ 3 in Conjecture 7.1. -/
theorem op_2274_alternating_order_sum_two_tight :
    group_element_order_sum (Equiv.Perm (Fin 2)) = 3 * group_element_order_sum (alternatingGroup (Fin 2)) := by
  have h_perm : group_element_order_sum (Equiv.Perm (Fin 2)) = 3 := by
    dsimp [group_element_order_sum]
    have h_univ : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [h_univ]
    have h_ne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
    rw [Finset.sum_pair h_ne]
    have h1 : orderOf (1 : Equiv.Perm (Fin 2)) = 1 := orderOf_one
    have h2 : orderOf (Equiv.swap (0 : Fin 2) (1 : Fin 2)) = 2 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [orderOf_eq_prime_iff]
      refine ⟨?_, by decide⟩
      ext x
      fin_cases x <;> decide
    rw [h1, h2]
  have h_alt : group_element_order_sum (alternatingGroup (Fin 2)) = 1 := by
    have : Subsingleton (alternatingGroup (Fin 2)) :=
      Fintype.card_le_one_iff_subsingleton.mp (by decide)
    dsimp [group_element_order_sum]
    have h (g : alternatingGroup (Fin 2)) : orderOf g = 1 := Subsingleton.orderOf_eq g
    simp_rw [h]
    simp
    decide
  rw [h_perm, h_alt]
