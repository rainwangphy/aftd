import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughSet

/-!
# connected_vertex_subset_count_through_set_of_card

Topic: graphs   Node: 7aa6cfbe0a47

Provenance: helper lemma. Multiroot block estimate for arXiv:2612.00029, Conjectures 1 and 51, sections 8.3 and 8.4. The classical st-numbering theorem is proved here from vertex-deletion connectivity.

The number of connected induced vertex subsets of a specified cardinality that contain every vertex in a prescribed finite set.
-/

noncomputable def connected_vertex_subset_count_through_set_of_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (k : ℕ) : ℕ := by
  classical exact (Finset.univ.filter (fun T : Finset V => T.card=k ∧ S⊆T ∧ (G.induce (T:Set V)).Connected)).card
