import AFTD.Prelude

/-!
# connected_vertex_subset_count_through_set

Topic: graphs   Node: d0d46a06bf35

Provenance: helper lemma. Multiroot block estimate for arXiv:2612.00029, Conjectures 1 and 51, sections 8.3 and 8.4. The classical st-numbering theorem is proved here from vertex-deletion connectivity.

The number of connected induced vertex subsets that contain every vertex in a prescribed finite set.
-/

noncomputable def connected_vertex_subset_count_through_set {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : ℕ := by
  classical exact (Finset.univ.filter (fun T : Finset V => S⊆T ∧ (G.induce (T:Set V)).Connected)).card
