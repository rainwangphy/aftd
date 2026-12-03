import AFTD.Prelude

/-!
# connected_vertex_subset_count_through

Topic: graphs   Node: 73ab59e7be27

Provenance: helper lemma. Rooted connected induced set counts for the re-hanging and block-comparison steps toward arXiv:2612.00029, Conjecture 1.

Count the finite vertex subsets containing the specified root whose induced subgraph is connected.
-/

noncomputable def connected_vertex_subset_count_through{V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun S : Finset V => v ∈ S ∧ (G.induce (S : Set V)).Connected)).card
