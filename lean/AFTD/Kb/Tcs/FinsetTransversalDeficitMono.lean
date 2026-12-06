import AFTD.Prelude
import AFTD.Kb.Tcs.FinsetTransversalNumber

/-!
# finset_transversal_deficit_mono

Topic: combinatorics   Node: 1ddeb87608fd

Provenance: helper lemma. Elementary deficit monotonicity for the deletion approach to arXiv:2612.00371, Conjecture 8.2.

For finite families G contained in F, provided every member of F is nonempty, the number of lists minus the transversal number cannot decrease when passing from G to F.
-/

theorem finset_transversal_deficit_mono {V : Type} [Fintype V] [DecidableEq V]
    (F G : Finset (Finset V)) (hGF : G ⊆ F)
    (hnonempty : ∀ E ∈ F, E.Nonempty) :
    G.card - finset_transversal_number G ≤ F.card - finset_transversal_number F := by
  classical
  have hτF : finset_transversal_number F ≤ finset_transversal_number G + (F \ G).card := by
    have hneG : ∀ E ∈ G, E.Nonempty := fun E hE => hnonempty E (hGF hE)
    have hmem₁ : { k : ℕ | ∃ T : Finset V, (∀ S ∈ G, (T ∩ S).Nonempty) ∧ T.card = k }.Nonempty := by
      refine ⟨(Finset.univ : Finset V).card, Finset.univ, ?_, rfl⟩
      intro S hS
      rw [Finset.univ_inter]
      exact hneG S hS
    obtain ⟨T, hT, hTcard⟩ : ∃ T : Finset V, (∀ S ∈ G, (T ∩ S).Nonempty) ∧ T.card = finset_transversal_number G := by
      have := Nat.sInf_mem hmem₁
      simpa [finset_transversal_number] using this
    have hneH : ∀ E ∈ F \ G, E.Nonempty := fun E hE => hnonempty E (Finset.mem_sdiff.mp hE).1
    let f : {E // E ∈ F \ G} → V := fun E => Classical.choose (hneH E.1 E.2)
    have hf_mem : ∀ (E : {E // E ∈ F \ G}), f E ∈ E.1 := fun E => Classical.choose_spec (hneH E.1 E.2)
    let W : Finset V := T ∪ (F \ G).attach.image f
    have hWcard : W.card ≤ finset_transversal_number G + (F \ G).card := by
      have h1 : W.card ≤ T.card + ((F \ G).attach.image f).card := Finset.card_union_le _ _
      have h2 : ((F \ G).attach.image f).card ≤ (F \ G).card := by
        calc ((F \ G).attach.image f).card ≤ (F \ G).attach.card := Finset.card_image_le
          _ = (F \ G).card := Finset.card_attach
      omega
    have hW : ∀ S ∈ F, (W ∩ S).Nonempty := by
      intro S hS
      by_cases hSG : S ∈ G
      · obtain ⟨x, hx⟩ := hT S hSG
        obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
        exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx1, hx2⟩⟩
      · have hSH : S ∈ F \ G := Finset.mem_sdiff.mpr ⟨hS, hSG⟩
        refine ⟨f ⟨S, hSH⟩, Finset.mem_inter.mpr ⟨?_, hf_mem ⟨S, hSH⟩⟩⟩
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨⟨S, hSH⟩, Finset.mem_attach _ _, rfl⟩
    have hmemF : W.card ∈ { k : ℕ | ∃ T : Finset V, (∀ S ∈ F, (T ∩ S).Nonempty) ∧ T.card = k } :=
      ⟨W, hW, rfl⟩
    have : finset_transversal_number F ≤ W.card := by
      unfold finset_transversal_number
      exact Nat.sInf_le hmemF
    omega
  have hτG : finset_transversal_number G ≤ G.card := by
    have hneG : ∀ E ∈ G, E.Nonempty := fun E hE => hnonempty E (hGF hE)
    let f : {E // E ∈ G} → V := fun E => Classical.choose (hneG E.1 E.2)
    have hf_mem : ∀ (E : {E // E ∈ G}), f E ∈ E.1 := fun E => Classical.choose_spec (hneG E.1 E.2)
    let W : Finset V := G.attach.image f
    have hWcard : W.card ≤ G.card := by
      calc W.card ≤ G.attach.card := Finset.card_image_le
        _ = G.card := Finset.card_attach
    have hW : ∀ S ∈ G, (W ∩ S).Nonempty := by
      intro S hS
      refine ⟨f ⟨S, hS⟩, Finset.mem_inter.mpr ⟨?_, hf_mem ⟨S, hS⟩⟩⟩
      exact Finset.mem_image.mpr ⟨⟨S, hS⟩, Finset.mem_attach _ _, rfl⟩
    have hmemG : W.card ∈ { k : ℕ | ∃ T : Finset V, (∀ S ∈ G, (T ∩ S).Nonempty) ∧ T.card = k } :=
      ⟨W, hW, rfl⟩
    have : finset_transversal_number G ≤ W.card := by
      unfold finset_transversal_number
      exact Nat.sInf_le hmemG
    omega
  have hcard : (F \ G).card = F.card - G.card := Finset.card_sdiff_of_subset hGF
  rw [hcard] at hτF
  have hcardle : G.card ≤ F.card := Finset.card_le_card hGF
  omega
