import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphJoin

/-!
# hypergraph_join_is_uniform

Topic: combinatorics   Node: 27ffa74937f8

Provenance: helper lemma. arXiv:2612.05804 Section 2

Given types V and W with decidable equality, if G : Finset (Finset V) is an r-uniform hypergraph (every hyperedge in G has cardinality r) and H : Finset (Finset W) is an s-uniform hypergraph (every hyperedge in H has cardinality s), then their join hypergraph_join G H is an (r+s)-uniform hypergraph on V ⊕ W (every hyperedge in hypergraph_join G H has cardinality r + s).
-/

/-- The join of an r-uniform and an s-uniform hypergraph is (r+s)-uniform. -/
theorem hypergraph_join_is_uniform {V W : Type*} [DecidableEq V] [DecidableEq W] {r s : ℕ} (G : Finset (Finset V)) (H : Finset (Finset W)) (hG : ∀ e ∈ G, e.card = r) (hH : ∀ f ∈ H, f.card = s) : ∀ k ∈ hypergraph_join G H, k.card = r + s := by
  intro k hk
  simp only [hypergraph_join, Finset.mem_biUnion, Finset.mem_image] at hk
  obtain ⟨e, he, f, hf, rfl⟩ := hk
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective,
    Finset.card_image_of_injective, hG e he, hH f hf]
  · exact Sum.inr_injective
  · exact Sum.inl_injective
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image] at hx hx'
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨b, _, h⟩ := hx'
    exact Sum.inr_ne_inl h
