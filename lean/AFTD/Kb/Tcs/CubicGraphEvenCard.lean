import AFTD.Prelude

/-!
# cubic_graph_even_card

Topic: graphs   Node: 0542b07f1973

Provenance: helper lemma. arXiv:2611.41176 Section 8

Every finite simple cubic graph has an even number of vertices.
-/

/-- Every finite simple cubic graph has an even number of vertices by the handshaking lemma. -/
theorem cubic_graph_even_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : ∀ v, G.degree v = 3) : Even (Fintype.card V) := by
  have h_sum : ∑ v, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have h_deg : ∑ v, G.degree v = 3 * Fintype.card V := by
    simp [h3, Finset.sum_const, mul_comm]
  have h_even : Even (3 * Fintype.card V) := by
    rw [← h_deg, h_sum]
    exact even_two_mul _
  rw [Nat.even_mul] at h_even
  rcases h_even with h | h
  · have : ¬ Even 3 := by decide
    exact (this h).elim
  · exact h
