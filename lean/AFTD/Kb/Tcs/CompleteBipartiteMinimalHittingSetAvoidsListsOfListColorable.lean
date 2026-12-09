import AFTD.Prelude
import AFTD.Kb.Tcs.IsListColorable
import AFTD.Kb.Tcs.MinimalHittingSets
import AFTD.Kb.Tcs.MinimalHittingSetsExistsSubsetOfHittingSet

/-!
# complete_bipartite_minimal_hitting_set_avoids_lists_of_list_colorable

Topic: graphs   Node: fbb653cba7a1

Provenance: helper lemma. arXiv:2612.00371 Lemma 2.1

Let m ≥ 1. If the complete bipartite graph K_{m,n} is colorable from a list assignment L, then there exists a minimal hitting set T of the lists on the first part such that no list on the second part is a subset of T.
-/

/-- A proper list coloring of a complete bipartite graph yields a minimal hitting set of the left lists that avoids all right lists. -/
theorem complete_bipartite_minimal_hitting_set_avoids_lists_of_list_colorable
    {α : Type*} [DecidableEq α] (m n : ℕ) (hm : 1 ≤ m)
    (L : Fin m ⊕ Fin n → Finset α)
    (hc : is_list_colorable (completeBipartiteGraph (Fin m) (Fin n)) L) :
    ∃ T ∈ minimal_hitting_sets (Finset.univ.image (L ∘ Sum.inl)),
      ∀ u : Fin n, ¬ L (Sum.inr u) ⊆ T := by
  change ∃ T ∈ minimal_hitting_sets (Finset.univ.image (fun i : Fin m => L (Sum.inl i))), ∀ u : Fin n, ¬ L (Sum.inr u) ⊆ T
  classical
  obtain ⟨c, hc⟩ := hc
  obtain ⟨T, hT, hTS⟩ := minimal_hitting_sets_exists_subset_of_hitting_set
    (Finset.univ.image (fun i : Fin m => L (Sum.inl i)))
    (Finset.univ.image (fun i : Fin m => c (Sum.inl i))) (by
      intro A hA
      rw [Finset.mem_image] at hA
      obtain ⟨i, -, rfl⟩ := hA
      exact ⟨c (Sum.inl i), Finset.mem_inter.2
        ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, hc _⟩⟩)
  refine ⟨T, hT, fun u hu => ?_⟩
  have h1 := hTS (hu (hc (Sum.inr u)))
  rw [Finset.mem_image] at h1
  obtain ⟨i, -, hi⟩ := h1
  have hadj : (completeBipartiteGraph (Fin m) (Fin n)).Adj (Sum.inl i) (Sum.inr u) := by
    simp [completeBipartiteGraph]
  exact c.valid hadj hi
