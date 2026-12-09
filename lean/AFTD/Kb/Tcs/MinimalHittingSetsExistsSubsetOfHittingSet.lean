import AFTD.Prelude
import AFTD.Kb.Tcs.MinimalHittingSets

/-!
# minimal_hitting_sets_exists_subset_of_hitting_set

Topic: graphs   Node: fe5d30a7888c

Provenance: helper lemma. Helper for arXiv:2612.00371, Lemma 2.1 (Covering criterion): every hitting set contains an inclusion-minimal one.

Let 𝒜 be a finite family of finite subsets of a type α with decidable equality and S a finite subset of α meeting every member of 𝒜 (for every A ∈ 𝒜, S ∩ A is nonempty). Then some T ∈ minimal_hitting_sets 𝒜 satisfies T ⊆ S.
-/

theorem minimal_hitting_sets_exists_subset_of_hitting_set {α : Type*} [DecidableEq α] (𝒜 : Finset (Finset α))
    (S : Finset α) (hS : ∀ A ∈ 𝒜, (S ∩ A).Nonempty) :
    ∃ T ∈ minimal_hitting_sets 𝒜, T ⊆ S := by
  classical
  have hne : (S.powerset.filter (fun T => ∀ A ∈ 𝒜, (T ∩ A).Nonempty)).Nonempty :=
    ⟨S, by rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨subset_rfl, hS⟩⟩
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  have key : ∀ S' : Finset α, S' ⊆ T → (∀ A ∈ 𝒜, (S' ∩ A).Nonempty) → S' = T := by
    intro S' hS' hhit
    have h1 := hmin S' (by
      rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨hS'.trans hT.1, hhit⟩)
    exact Finset.eq_of_subset_of_card_le hS' h1
  refine ⟨T, ?_, hT.1⟩
  unfold minimal_hitting_sets
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, hT.2, ?_⟩
  · have h2 : T ∩ 𝒜.biUnion id = T := by
      apply key _ Finset.inter_subset_left
      intro A hA
      obtain ⟨x, hx⟩ := hT.2 A hA
      rw [Finset.mem_inter] at hx
      refine ⟨x, ?_⟩
      simp only [Finset.mem_inter, Finset.mem_biUnion, id]
      exact ⟨⟨hx.1, A, hA, hx.2⟩, hx.2⟩
    rw [← h2]; exact Finset.inter_subset_right
  · intro S' hS' hhit
    rw [Finset.mem_ssubsets] at hS'
    exact hS'.ne (key S' hS'.subset hhit)
