import AFTD.Prelude

/-!
# ejr_equal_block_selection

Topic: social_choice   Node: a8d8f2b048bf

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. Reserving seats for disjoint groups in the monotone core construction for all prefix sizes.

For any p positive there are disjoint voter groups of size p such that each p-set meets a selected group with at least as many common approved candidates.
-/

open Finset

theorem ejr_equal_block_selection {n m p : ℕ} (A : Fin n → Finset (Fin m)) (hp : 0 < p) :
    ∃ R : Finset (Finset (Fin n)), (∀ B ∈ R, B.card = p) ∧
      (∀ B ∈ R, ∀ C ∈ R, B ≠ C → Disjoint B C) ∧
      ∀ G : Finset (Fin n), G.card = p → ∃ B ∈ R, ¬ Disjoint G B ∧
        (univ.filter fun c => ∀ i ∈ G, c ∈ A i).card ≤
        (univ.filter fun c => ∀ i ∈ B, c ∈ A i).card := by
  classical
  let cap (B : Finset (Fin n)) := (univ.filter fun c => ∀ i ∈ B, c ∈ A i).card
  have pack (S : Finset (Fin n)) :
      ∃ R : Finset (Finset (Fin n)), (∀ B ∈ R, B ⊆ S ∧ B.card = p) ∧
        (∀ B ∈ R, ∀ C ∈ R, B ≠ C → Disjoint B C) ∧
        ∀ G ∈ S.powersetCard p, ∃ B ∈ R, ¬ Disjoint G B ∧ cap G ≤ cap B := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases e : (S.powersetCard p).Nonempty
      · obtain ⟨B, hB, best⟩ := exists_max_image _ cap e
        obtain ⟨sub, size⟩ := mem_powersetCard.mp hB
        have pos : B.Nonempty := card_pos.mp (by rw [size]; exact hp)
        obtain ⟨R, good, sep, hit⟩ := ih (S \ B) (sdiff_ssubset sub pos)
        have away (C) (hc : C ∈ R) : Disjoint C B :=
          Finset.disjoint_left.mpr fun _ hx => (mem_sdiff.mp ((good C hc).1 hx)).2
        refine ⟨insert B R, ?_, ?_, ?_⟩
        · intro C hc
          rcases mem_insert.mp hc with rfl | hc
          · exact ⟨sub, size⟩
          · exact ⟨(good C hc).1.trans sdiff_subset, (good C hc).2⟩
        · intro C hc D hd ne
          rcases mem_insert.mp hc with rfl | hc
          · rcases mem_insert.mp hd with rfl | hd
            · exact (ne rfl).elim
            · exact (away D hd).symm
          · rcases mem_insert.mp hd with he | hd
            · rw [he]
              exact away C hc
            · exact sep C hc D hd ne
        · intro G hg
          by_cases dis : Disjoint G B
          · obtain ⟨gs, gp⟩ := mem_powersetCard.mp hg
            have gr : G ⊆ S \ B := fun _ hx =>
              mem_sdiff.mpr ⟨gs hx, Finset.disjoint_left.mp dis hx⟩
            obtain ⟨C, hc, hd, hcap⟩ := hit G (mem_powersetCard.mpr ⟨gr, gp⟩)
            exact ⟨C, mem_insert_of_mem hc, hd, hcap⟩
          · exact ⟨B, mem_insert_self _ _, dis, best G hg⟩
      · refine ⟨∅, by simp, by simp, ?_⟩
        intro G hg
        exact (e ⟨G, hg⟩).elim
  obtain ⟨R, good, sep, hit⟩ := pack univ
  exact ⟨R, fun B hb => (good B hb).2, sep, fun G hg =>
    hit G (mem_powersetCard.mpr ⟨subset_univ G, hg⟩)⟩
