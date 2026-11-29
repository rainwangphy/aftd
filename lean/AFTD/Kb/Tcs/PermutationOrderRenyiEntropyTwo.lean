import AFTD.Prelude
import AFTD.Kb.Tcs.PermutationOrderRenyiEntropy
import AFTD.Kb.Tcs.PermutationOrderProb
import AFTD.Kb.Tcs.PermutationOrders

/-!
# permutation_order_renyi_entropy_two

Topic: information   Node: 4aa1418f8e87

Provenance: helper lemma. arXiv:2605.15063

For every real q ≠ 1, the order-q Rényi entropy permutation_order_renyi_entropy q 2 of the permutation order distribution on S_2 equals Real.log 2.
-/

lemma permutation_order_renyi_entropy_two_univ :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have h2 : (1 : Equiv.Perm (Fin 2)) 0 = (Equiv.swap (0 : Fin 2) 1) 0 := by rw [h]
    simp at h2
  have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by simp [Fintype.card_perm]
  symm
  apply Finset.eq_univ_of_card
  rw [Finset.card_pair hne, hcard]

lemma permutation_order_renyi_entropy_two_orderOf_swap :
    orderOf (Equiv.swap (0 : Fin 2) 1) = 2 := by
  have hne : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by
    intro h
    have h' : (Equiv.swap (0 : Fin 2) 1) 0 = (1 : Equiv.Perm (Fin 2)) 0 := by rw [h]
    simp at h'
  have hsq : (Equiv.swap (0 : Fin 2) 1) ^ 2 = 1 := by
    rw [sq, Equiv.swap_mul_self]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime hsq hne

lemma permutation_order_renyi_entropy_two_orders :
    permutation_orders 2 = {1, 2} := by
  unfold permutation_orders
  rw [permutation_order_renyi_entropy_two_univ]
  simp [orderOf_one, permutation_order_renyi_entropy_two_orderOf_swap]

lemma permutation_order_renyi_entropy_two_prob_one :
    permutation_order_prob 2 1 = 1 / 2 := by
  unfold permutation_order_prob
  rw [permutation_order_renyi_entropy_two_univ]
  have hfilt : (Finset.filter (fun σ : Equiv.Perm (Fin 2) => orderOf σ = 1) {1, Equiv.swap 0 1}) = {1} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl | rfl), ho⟩
      · rfl
      · rw [permutation_order_renyi_entropy_two_orderOf_swap] at ho; norm_num at ho
    · rintro rfl
      exact ⟨Or.inl rfl, orderOf_one⟩
  rw [hfilt]
  simp

lemma permutation_order_renyi_entropy_two_prob_two :
    permutation_order_prob 2 2 = 1 / 2 := by
  unfold permutation_order_prob
  rw [permutation_order_renyi_entropy_two_univ]
  have hfilt : (Finset.filter (fun σ : Equiv.Perm (Fin 2) => orderOf σ = 2) {1, Equiv.swap 0 1}) = {Equiv.swap 0 1} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl | rfl), ho⟩
      · rw [orderOf_one] at ho; norm_num at ho
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, permutation_order_renyi_entropy_two_orderOf_swap⟩
  rw [hfilt]
  simp

/-- The order-q Rényi entropy of the permutation order in S_2 is log 2 for any q ≠ 1. -/
theorem permutation_order_renyi_entropy_two (q : ℝ) (hq : q ≠ 1) : permutation_order_renyi_entropy q 2 = Real.log 2 := by
  unfold permutation_order_renyi_entropy
  rw [permutation_order_renyi_entropy_two_orders]
  have hne : (1 : ℕ) ∉ ({2} : Finset ℕ) := by simp
  rw [Finset.sum_insert hne, Finset.sum_singleton]
  rw [permutation_order_renyi_entropy_two_prob_one, permutation_order_renyi_entropy_two_prob_two]
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  have hne1 : (2 : ℝ) ≠ 0 := by norm_num
  have hne2 : ((1 / 2 : ℝ) ^ q) ≠ 0 := by positivity
  have hsum : (1 / 2 : ℝ) ^ q + (1 / 2 : ℝ) ^ q = 2 * (1 / 2 : ℝ) ^ q := by ring
  rw [hsum]
  rw [Real.log_mul hne1 hne2]
  rw [Real.log_rpow hpos]
  have hlog_half : Real.log (1 / 2 : ℝ) = - Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [hlog_half]
  have hsub : 1 - q ≠ 0 := by
    intro h
    apply hq
    linarith
  have hring : Real.log 2 + q * -Real.log 2 = (1 - q) * Real.log 2 := by ring
  rw [hring]
  exact mul_div_cancel_left₀ (Real.log 2) hsub
