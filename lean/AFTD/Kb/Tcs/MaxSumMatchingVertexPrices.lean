import AFTD.Prelude

/-!
# max_sum_matching_vertex_prices

Topic: combinatorics   Node: 25e54c20a0a6

Provenance: helper lemma. Endpoint comparison for the unequal length six-point obstruction to OP-4871, extending the edge deficits in experiment 102326.

Label endpoints in a normed additive commutative group by Fin n times Bool. Suppose the ith pair has distance twice r i, all distances are at most the sum of their two endpoint prices, with the price of either endpoint of pair i equal to r i, and all distances between different pairs are strictly below their price sums. Every permutation then gives total length at most that of the original pairs, strictly less if any resulting pair mixes original indices.
-/

theorem max_sum_matching_vertex_prices (E : Type*) [NormedAddCommGroup E]
    (n : ℕ) (p : Fin n × Bool → E) (r : Fin n → ℝ)
    (len : ∀ i, ‖p (i,false) - p (i,true)‖ = 2 * r i)
    (le : ∀ a b, ‖p a - p b‖ ≤ r a.1 + r b.1)
    (lt : ∀ a b, a.1 ≠ b.1 → ‖p a - p b‖ < r a.1 + r b.1) :
    ∀ σ : Equiv.Perm (Fin n × Bool),
      (∑ i : Fin n, ‖p (σ (i,false)) - p (σ (i,true))‖) ≤
        (∑ i : Fin n, ‖p (i,false) - p (i,true)‖) ∧
      ((∃ i, (σ (i,false)).1 ≠ (σ (i,true)).1) →
        (∑ i : Fin n, ‖p (σ (i,false)) - p (σ (i,true))‖) <
          ∑ i : Fin n, ‖p (i,false) - p (i,true)‖) := by
  intro σ
  have cost : (∑ i, (r (σ (i,false)).1 + r (σ (i,true)).1)) =
      ∑ i, ‖p (i,false) - p (i,true)‖ := by
    have h := Equiv.sum_comp σ (fun a => r a.1)
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
    simp only [Fintype.sum_bool] at h
    simp_rw [len,two_mul]
    refine Eq.trans ?_ h
    exact Finset.sum_congr rfl fun i _ => add_comm _ _
  rw [← cost]
  constructor
  · exact Finset.sum_le_sum fun i _ => le _ _
  · rintro ⟨i,hi⟩
    exact Finset.sum_lt_sum (fun j _ => le _ _) ⟨i,Finset.mem_univ _,lt _ _ hi⟩
