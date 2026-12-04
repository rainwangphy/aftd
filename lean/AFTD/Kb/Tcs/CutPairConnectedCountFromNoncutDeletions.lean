import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor

/-!
# cut_pair_connected_count_from_noncut_deletions

Topic: graphs   Node: a8ff47bfba86

Provenance: helper lemma. Rooted deletion counting toward OP-2743, arXiv:2612.00029.

For a connected finite graph and two vertices, the number of connected vertex sets containing both is at least one plus the number of noncut vertices distinct from the two specified vertices.
-/

theorem cut_pair_connected_count_from_noncut_deletions
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hg : G.Connected) (r x : V) :
    1 + ((((Finset.univ : Finset V) \ CycleCut1491.cuts G).erase r).erase x).card ≤
      connected_vertex_subset_count_through_two G r x := by
  classical
  let S := (((Finset.univ : Finset V) \ CycleCut1491.cuts G).erase r).erase x
  let f : V → Finset V := fun v => (Finset.univ : Finset V).erase v
  let target : Finset (Finset V) := (Finset.univ : Finset (Finset V)).filter
    (fun T : Finset V => r ∈ T ∧ x ∈ T ∧ (G.induce (T : Set V)).Connected)
  have hinj : Function.Injective f := by
    intro a b h
    by_contra hne
    have ha : a ∈ f a := by
      rw [h]
      simp [f, hne, Ne.symm hne]
    simpa [f] using ha
  have hfull : (Finset.univ : Finset V) ∉ S.image f := by
    intro h
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h
    have bad : v ∈ f v := by rw [hv]; simp
    simpa [f] using bad
  have hsub : insert (Finset.univ : Finset V) (S.image f) ⊆ target := by
    intro T hT
    rcases Finset.mem_insert.mp hT with hT | hT
    · subst T
      simp only [target, Finset.mem_filter, Finset.mem_univ, true_and]
      have he : ((Finset.univ : Finset V) : Set V) = Set.univ := by ext y; simp
      rw [he]
      exact G.induceUnivIso.connected_iff.mpr hg
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hT
      have hv' : v ≠ x ∧ v ≠ r ∧ v ∉ CycleCut1491.cuts G := by
        simpa only [S, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and] using hv
      have hdel : (G.induce ({v}ᶜ : Set V)).Connected := by
        simpa [CycleCut1491.cuts] using hv'.2.2
      have hset : ((f v : Finset V) : Set V) = ({v}ᶜ : Set V) := by
        ext y
        simp [f]
      simp only [target, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      · simp [f, hv'.2.1, Ne.symm hv'.2.1]
      · simp [f, hv'.1, Ne.symm hv'.1]
      · rw [hset]
        exact hdel
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hfull, Finset.card_image_of_injective S hinj] at hc
  have htarget : target.card = connected_vertex_subset_count_through_two G r x := by
    unfold connected_vertex_subset_count_through_two
    congr 1
    ext T
    simp only [target, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [htarget] at hc
  simpa only [S, Nat.add_comm] using hc
