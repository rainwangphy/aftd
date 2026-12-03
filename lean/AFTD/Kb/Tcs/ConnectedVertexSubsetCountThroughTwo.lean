import AFTD.Prelude

/-!
# connected_vertex_subset_count_through_two

Topic: graphs   Node: 298128c5cd04

Provenance: helper lemma. Two-root connected set counts for terminal-block half-avoidance toward arXiv:2612.00029, Conjecture 1.

Count the nonempty connected induced vertex subsets containing both specified vertices; they need not be distinct.
-/

noncomputable def connected_vertex_subset_count_through_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun S : Finset V =>
    u ∈ S ∧ v ∈ S ∧ (G.induce (S : Set V)).Connected)).card
