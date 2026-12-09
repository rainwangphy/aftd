import AFTD.Prelude

/-!
# op309_cubic_outside_edge_count

Topic: graphs   Node: 39485756179a

Provenance: helper lemma. Helper for op309_acyclic_leaf_interaction_acyclic_source (OP-309 almost-star port route).

In a graph where every vertex has exactly three neighbours, for every vertex z the number of edges at z outside the selected set R plus the number of edges of R at z is 3.
-/

theorem op309_cubic_outside_edge_count
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset G.edgeSet) (hcub : ∀ v, (G.neighborSet v).ncard = 3) (z : V) :
    ((G.incidenceFinset z).filter (fun s => s ∉ R.image Subtype.val)).card +
      (R.filter fun e => z ∈ e.1).card = 3 := by
  classical
  have hdeg : G.degree z = 3 := by
    rw [← hcub z, Set.ncard_eq_toFinset_card']; rfl
  have h3 : (G.incidenceFinset z).card = 3 := by
    rw [G.card_incidenceFinset_eq_degree, hdeg]
  have h2 : (R.filter fun e => z ∈ e.1).card =
      ((G.incidenceFinset z).filter (fun s => s ∈ R.image Subtype.val)).card := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    congr 1
    ext s
    simp only [Finset.mem_image, Finset.mem_filter, SimpleGraph.mem_incidenceFinset]
    constructor
    · rintro ⟨g, ⟨hg, hz⟩, rfl⟩; exact ⟨⟨g.2, hz⟩, g, hg, rfl⟩
    · rintro ⟨hinc, g, hg, rfl⟩; exact ⟨g, ⟨hg, hinc.2⟩, rfl⟩
  rw [h2, add_comm, Finset.card_filter_add_card_filter_not, h3]
