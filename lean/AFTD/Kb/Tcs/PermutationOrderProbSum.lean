import AFTD.Prelude
import AFTD.Kb.Tcs.PermutationOrders
import AFTD.Kb.Tcs.PermutationOrderProb

/-!
# permutation_order_prob_sum

Topic: information   Node: 58f197f685d4

Provenance: helper lemma. arXiv:2605.15063

For every natural number n, the sum of permutation_order_prob n m over all m in permutation_orders n equals 1.
-/

/-- The sum of permutation order probabilities over all distinct orders in S_n is 1. -/
theorem permutation_order_prob_sum (n : ℕ) : ∑ m ∈ permutation_orders n, permutation_order_prob n m = 1 := by
  have hcard : ∑ m ∈ permutation_orders n, (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => orderOf σ = m)).card
      = n.factorial := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (t := permutation_orders n) (f := orderOf) (by
        intro x _
        exact Finset.mem_image_of_mem _ (Finset.mem_univ x))
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h
    simpa using h.symm
  simp only [permutation_order_prob]
  rw [← Finset.sum_div]
  rw [show ∑ m ∈ permutation_orders n, ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => orderOf σ = m)).card : ℝ) = (n.factorial : ℝ) from by exact_mod_cast hcard]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
