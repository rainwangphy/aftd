import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsNonprimeFactorable
import AFTD.Kb.Tcs.NonprimeMatrixProductOddOrderNoMatchingFactor

/-!
# nonprime_matrix_product_odd_order_factorable_iff

Topic: graphs   Node: 699c7021fe92

Provenance: helper lemma. arXiv:2512.24864, Section 3

For any simple graph G on a finite vertex set V of odd cardinality, G is nonprime factorable if and only if G is connected and its integer adjacency matrix factors as the product of the integer adjacency matrices of two simple graphs on V.
-/

open scoped Classical in
/-- On odd order, a connected graph is nonprime factorable iff its integer adjacency matrix factors as the product of two simple graph adjacency matrices. -/
theorem nonprime_matrix_product_odd_order_factorable_iff {V : Type*} [Fintype V]
    (hodd : Odd (Fintype.card V)) (G : SimpleGraph V) :
    simple_graph_is_nonprime_factorable G ↔
      G.Connected ∧ ∃ H K : SimpleGraph V, G.adjMatrix ℤ = H.adjMatrix ℤ * K.adjMatrix ℤ := by
  unfold simple_graph_is_nonprime_factorable
  constructor
  · rintro ⟨hconn, H, K, hprod, _, _⟩
    exact ⟨hconn, H, K, hprod⟩
  · rintro ⟨hconn, H, K, hprod⟩
    exact ⟨hconn, H, K, hprod,
      nonprime_matrix_product_odd_order_no_matching_factor hodd H,
      nonprime_matrix_product_odd_order_no_matching_factor hodd K⟩
