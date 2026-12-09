import AFTD.Prelude
import AFTD.Kb.Tcs.IsListColorable
import AFTD.Kb.Tcs.MinimalHittingSets

/-!
# complete_bipartite_list_colorable_of_minimal_hitting_set_avoids_lists

Topic: graphs   Node: 12db41a32748

Provenance: helper lemma. arXiv:2612.00371 Lemma 2.1

Let L be a list assignment on the complete bipartite graph K_{m,n}. If there exists a minimal hitting set T of the lists on the first part such that no list on the second part is a subset of T, then K_{m,n} is colorable from L.
-/

/-- A complete bipartite graph is list-colorable if there is a minimal hitting set of the left lists containing no right list. -/
theorem complete_bipartite_list_colorable_of_minimal_hitting_set_avoids_lists
    {α : Type*} [DecidableEq α] (m n ℓ : ℕ)
    (L : Fin m ⊕ Fin n → Finset α)
    (T : Finset α) (hT : T ∈ minimal_hitting_sets (Finset.univ.image (L ∘ Sum.inl)))
    (havoid : ∀ u : Fin n, ¬ L (Sum.inr u) ⊆ T) :
    is_list_colorable (completeBipartiteGraph (Fin m) (Fin n)) L := by
  change T ∈ minimal_hitting_sets (Finset.univ.image (fun i : Fin m => L (Sum.inl i))) at hT
  classical
  unfold minimal_hitting_sets at hT
  rw [Finset.mem_filter] at hT
  have h1 : ∀ i : Fin m, ∃ x, x ∈ T ∧ x ∈ L (Sum.inl i) := by
    intro i
    obtain ⟨x, hx⟩ := hT.2.1 _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
    exact ⟨x, Finset.mem_inter.1 hx⟩
  have h2 : ∀ u : Fin n, ∃ x, x ∈ L (Sum.inr u) ∧ x ∉ T := by
    intro u
    have := havoid u
    rw [Finset.not_subset] at this
    exact this
  choose f hf using h1
  choose k hk using h2
  refine ⟨SimpleGraph.Coloring.mk (Sum.elim f k) ?_, ?_⟩
  · rintro (i | u) (j | w) hadj
    · simp [completeBipartiteGraph] at hadj
    · simp only [Sum.elim_inl, Sum.elim_inr]
      intro h; exact (hk w).2 (h ▸ (hf i).1)
    · simp only [Sum.elim_inl, Sum.elim_inr]
      intro h; exact (hk u).2 (h ▸ (hf j).1)
    · simp [completeBipartiteGraph] at hadj
  · rintro (i | u)
    · exact (hf i).2
    · exact (hk u).1
