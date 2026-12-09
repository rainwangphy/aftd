import AFTD.Prelude
import AFTD.Kb.Tcs.IsListColorable
import AFTD.Kb.Tcs.MinimalHittingSets
import AFTD.Kb.Tcs.IsAdmissibleFamily
import AFTD.Kb.Tcs.MinimalHittingSetsExistsSubsetOfHittingSet
import AFTD.Kb.Tcs.CompleteBipartiteMinimalHittingSetAvoidsListsOfListColorable
import AFTD.Kb.Tcs.CompleteBipartiteListColorableOfMinimalHittingSetAvoidsLists

/-!
# complete_bipartite_choosability_covering_criterion

Topic: graphs   Node: c17d87e1c09d

Provenance: formalization of a published result. Source: arXiv:2612.00371, Lemma 2.1 (Covering criterion)

Let α be a type with decidable equality and m ≥ 1, ℓ ≥ 1 natural numbers. (1) For every n ≥ 1 and every list assignment L : Fin m ⊕ Fin n → Finset α with (L v).card = ℓ for all v: the complete bipartite graph completeBipartiteGraph (Fin m) (Fin n) is not colourable from L (¬ is_list_colorable) if and only if for every T ∈ minimal_hitting_sets (Finset.univ.image (fun i : Fin m => L (Sum.inl i))), i.e. every inclusion-minimal hitting set of the lists on the left part, there is a right vertex u : Fin n with L (Sum.inr u) ⊆ T. (2) For every family F : Fin m → Finset α with (F i).card = ℓ for all i: there exist n ≥ 1 and a list assignment L : Fin m ⊕ Fin n → Finset α with L (Sum.inl i) = F i for all i, (L v).card = ℓ for all v, and K_{m,n} not colourable from L, if and only if is_admissible_family ℓ (Finset.univ.image F), i.e. every minimal hitting set of F has at least ℓ elements. The statement is the conjunction of (1) and (2).
-/

theorem complete_bipartite_choosability_covering_criterion
    {α : Type*} [DecidableEq α] (m ℓ : ℕ) (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) :
    (∀ n : ℕ, 1 ≤ n → ∀ L : Fin m ⊕ Fin n → Finset α, (∀ v, (L v).card = ℓ) →
      (¬ is_list_colorable (completeBipartiteGraph (Fin m) (Fin n)) L ↔
        ∀ T ∈ minimal_hitting_sets (Finset.univ.image (fun i : Fin m => L (Sum.inl i))),
          ∃ u : Fin n, L (Sum.inr u) ⊆ T)) ∧
    (∀ F : Fin m → Finset α, (∀ i, (F i).card = ℓ) →
      ((∃ n : ℕ, 1 ≤ n ∧ ∃ L : Fin m ⊕ Fin n → Finset α,
          (∀ i, L (Sum.inl i) = F i) ∧ (∀ v, (L v).card = ℓ) ∧
          ¬ is_list_colorable (completeBipartiteGraph (Fin m) (Fin n)) L) ↔
        is_admissible_family ℓ (Finset.univ.image F))) := by
  classical
  have part1 : ∀ n : ℕ, ∀ L : Fin m ⊕ Fin n → Finset α,
      (¬ is_list_colorable (completeBipartiteGraph (Fin m) (Fin n)) L ↔
        ∀ T ∈ minimal_hitting_sets (Finset.univ.image (fun i : Fin m => L (Sum.inl i))),
          ∃ u : Fin n, L (Sum.inr u) ⊆ T) := by
    intro n L
    constructor
    · intro hnc T hT
      by_contra hno
      exact hnc (complete_bipartite_list_colorable_of_minimal_hitting_set_avoids_lists m n ℓ L T hT (fun u hu => hno ⟨u, hu⟩))
    · intro h hc
      obtain ⟨T, hT, hav⟩ := complete_bipartite_minimal_hitting_set_avoids_lists_of_list_colorable m n hm L hc
      obtain ⟨u, hu⟩ := h T hT
      exact hav u hu
  refine ⟨fun n _ L _ => part1 n L, ?_⟩
  intro F hF
  constructor
  · rintro ⟨n, -, L, hLF, hL, hnc⟩ T hT
    have hfam : (fun i : Fin m => L (Sum.inl i)) = F := funext hLF
    obtain ⟨u, hu⟩ := (part1 n L).1 hnc T (by rw [hfam]; exact hT)
    rw [← hL (Sum.inr u)]
    exact Finset.card_le_card hu
  · intro hadm
    have hne : (minimal_hitting_sets (Finset.univ.image F)).Nonempty := by
      obtain ⟨T, hT, -⟩ := minimal_hitting_sets_exists_subset_of_hitting_set (Finset.univ.image F)
        ((Finset.univ.image F).biUnion id) (by
          intro A hA
          have hA' := hA
          rw [Finset.mem_image] at hA'
          obtain ⟨i, -, rfl⟩ := hA'
          have hpos : 0 < (F i).card := by rw [hF i]; exact hℓ
          obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
          refine ⟨x, Finset.mem_inter.2 ⟨?_, hx⟩⟩
          simp only [Finset.mem_biUnion, id]
          exact ⟨F i, hA, hx⟩)
      exact ⟨T, hT⟩
    have hC : ∀ T : {T // T ∈ minimal_hitting_sets (Finset.univ.image F)},
        ∃ C : Finset α, C ⊆ T.1 ∧ C.card = ℓ := fun T =>
      Finset.exists_subset_card_eq (hadm T.1 T.2)
    choose C hC using hC
    let e := (minimal_hitting_sets (Finset.univ.image F)).equivFin
    refine ⟨(minimal_hitting_sets (Finset.univ.image F)).card, Finset.card_pos.2 hne,
      Sum.elim F (fun u => C (e.symm u)), fun i => rfl, ?_, ?_⟩
    · rintro (i | u)
      · exact hF i
      · exact (hC _).2
    · rw [part1]
      intro T hT
      refine ⟨e ⟨T, hT⟩, ?_⟩
      simp only [Sum.elim_inr, Equiv.symm_apply_apply]
      exact (hC ⟨T, hT⟩).1
