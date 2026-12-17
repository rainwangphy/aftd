import AFTD.Prelude

/-!
# nonprime_matrix_product_odd_order_no_matching_factor

Topic: graphs   Node: a62fbdbdf047

Provenance: helper lemma. arXiv:2512.24864, Remark 3.13

For any finite vertex type V of odd cardinality and any simple graph H on V, H is not 1-regular.
-/

open scoped Classical in
/-- A simple graph on an odd number of vertices cannot be 1-regular (a perfect matching). -/
theorem nonprime_matrix_product_odd_order_no_matching_factor {V : Type*} [Fintype V]
    (hodd : Odd (Fintype.card V)) (H : SimpleGraph V) :
    ¬ H.IsRegularOfDegree 1 := by
  intro h
  have hsum : ∑ v, H.degree v = 2 * H.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges H
  have hcard : ∑ v, H.degree v = Fintype.card V := by
    calc
      ∑ v, H.degree v = ∑ _v : V, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro v _
        exact h v
      _ = Fintype.card V := by simp
  rw [hcard] at hsum
  rcases hodd with ⟨k, hk⟩
  omega
