import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsIsolateFree

/-!
# op_2884_partial_isolate_free_six_edges_card_le_twelve

Topic: combinatorics   Node: 324bb9e406c6

Provenance: helper lemma. arXiv:2612.02508 Theorem 1.2

Every isolate-free simple graph G on a finite vertex type V with exactly 6 edges has at most 12 vertices.
-/

/-- Every isolate-free simple graph with 6 edges has at most 12 vertices. -/
theorem op_2884_partial_isolate_free_six_edges_card_le_twelve {V : Type*} [Fintype V] (G : SimpleGraph V) (hiso : simple_graph_is_isolate_free G) (he : Nat.card G.edgeSet = 6) : Fintype.card V ≤ 12 := by
  classical
  have h_deg_ge_one : ∀ v : V, 1 ≤ G.degree v := by
    intro v
    obtain ⟨w, hw⟩ := hiso v
    have : w ∈ G.neighborFinset v := by
      rw [SimpleGraph.mem_neighborFinset]
      exact hw
    exact Finset.card_pos.mpr ⟨w, this⟩
  have h_sum_le : ∑ v : V, 1 ≤ ∑ v : V, G.degree v := by
    apply Finset.sum_le_sum
    intro v _
    exact h_deg_ge_one v
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h_sum_le
  have h_handshake : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have h_card_edge : G.edgeFinset.card = 6 := by
    rw [← he, SimpleGraph.edgeFinset, Nat.card_eq_card_toFinset]
  rw [h_handshake, h_card_edge] at h_sum_le
  exact h_sum_le
