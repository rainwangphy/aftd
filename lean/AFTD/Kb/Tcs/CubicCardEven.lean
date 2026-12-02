import AFTD.Prelude

/-!
# cubic_card_even

Topic: graphs   Node: ee226a7afcc6

Provenance: helper lemma. arXiv:2611.41176 Section 7.2

Every finite simple cubic graph (a simple graph where every vertex has degree 3) on a finite vertex set $V$ has an even number of vertices, that is, $\mathrm{Even}(\mathrm{card}(V))$.
-/

/-- Every finite simple cubic graph has even order. -/
theorem cubic_card_even {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : ∀ v, G.degree v = 3) : Even (Fintype.card V) := by
  have h_sum : ∑ v, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have h_sum3 : ∑ v, G.degree v = 3 * Fintype.card V := by
    simp [hcubic, mul_comm]
  have h_even : Even (3 * Fintype.card V) := by
    rw [← h_sum3, h_sum]
    exact even_two_mul _
  rcases Nat.even_mul.mp h_even with h3 | hV
  · have : ¬ Even 3 := by decide
    contradiction
  · exact hV
