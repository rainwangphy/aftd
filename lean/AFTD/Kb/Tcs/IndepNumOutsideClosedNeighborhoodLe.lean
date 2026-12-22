import AFTD.Prelude
import AFTD.Kb.Tcs.ClosedNeighborSet

/-!
# indep_num_outside_closed_neighborhood_le

Topic: combinatorics   Node: b643b1f9d1de

Provenance: helper lemma. arXiv:2612.30807 Lemma 2.2

For any finite simple graph H and any independent set I of H, the independence number of the subgraph induced by the vertices outside the closed neighborhood of I, plus the cardinality of I, is at most the independence number of H.
-/

/-- The independence number outside the closed neighborhood of an independent set I is at most alpha(H) - |I|. -/
theorem indep_num_outside_closed_neighborhood_le
    {V : Type*} [Fintype V] (H : SimpleGraph V) (I : Set V)
    (hI : H.IsIndepSet I) :
    (H.induce (closed_neighbor_set H I)ᶜ).indepNum + Nat.card I ≤ H.indepNum := by
  classical
  set S : Set V := (closed_neighbor_set H I)ᶜ with hS
  obtain ⟨J, hJmax⟩ := SimpleGraph.maximumIndepSet_exists (G := H.induce S)
  have hJind : (H.induce S).IsIndepSet (J : Set S) := hJmax.isIndepSet
  have hJcard : J.card = (H.induce S).indepNum :=
    SimpleGraph.maximumIndepSet_card_eq_indepNum J hJmax
  let e : S ↪ V := Function.Embedding.subtype (fun v => v ∈ S)
  let K : Finset V := I.toFinset ∪ J.map e
  have hdisj : Disjoint I.toFinset (J.map e) := by
    rw [Finset.disjoint_left]
    intro x hxI hxJ
    rw [Finset.mem_map] at hxJ
    obtain ⟨a, ha, hxa⟩ := hxJ
    have hxI' : x ∈ I := by simpa using hxI
    have hxS : x ∈ S := by rw [← hxa]; exact a.property
    have : x ∈ closed_neighbor_set H I := ⟨x, hxI', Or.inl rfl⟩
    exact hxS this
  have hKcard : K.card = (H.induce S).indepNum + Nat.card I := by
    have hu := (Finset.card_union_eq_card_add_card).mpr hdisj
    rw [hu, Finset.card_map, hJcard]
    have hcardI : I.toFinset.card = Nat.card I := by
      rw [Set.toFinset_card, Nat.card_eq_fintype_card]
    rw [hcardI, Nat.add_comm]
  have hKind : H.IsIndepSet (K : Set V) := by
    rw [SimpleGraph.isIndepSet_iff, Set.Pairwise]
    intro x hx y hy hxy
    simp only [K, Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
    rcases hx with hxI | hxJ
    · have hxI' : x ∈ I := by simpa using hxI
      rcases hy with hyI | hyJ
      · have hyI' : y ∈ I := by simpa using hyI
        exact hI hxI' hyI' hxy
      · rw [Finset.mem_map] at hyJ
        obtain ⟨b, hb, hyb⟩ := hyJ
        intro hadj
        have hbS : e b ∈ S := b.property
        apply hbS
        refine ⟨x, hxI', Or.inr ?_⟩
        rw [hyb]
        exact hadj
    · rcases hy with hyI | hyJ
      · have hyI' : y ∈ I := by simpa using hyI
        rw [Finset.mem_map] at hxJ
        obtain ⟨a, ha, hxa⟩ := hxJ
        intro hadj
        have haS : e a ∈ S := a.property
        apply haS
        refine ⟨y, hyI', Or.inr ?_⟩
        rw [hxa]
        exact hadj.symm
      · rw [Finset.mem_map] at hxJ
        rw [Finset.mem_map] at hyJ
        obtain ⟨a, ha, hxa⟩ := hxJ
        obtain ⟨b, hb, hyb⟩ := hyJ
        have hab : a ≠ b := by
          intro hab
          apply hxy
          rw [← hxa, ← hyb, hab]
        have hnotadj : ¬ H.Adj a.val b.val := by
          have h := hJind ha hb hab
          simpa [SimpleGraph.induce_adj] using h
        intro hadj
        have hxa' : a.val = x := hxa
        have hyb' : b.val = y := hyb
        exact hnotadj (by rw [hxa', hyb']; exact hadj)
  have := SimpleGraph.IsIndepSet.card_le_indepNum hKind
  rw [hKcard] at this
  exact this
