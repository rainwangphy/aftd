import AFTD.Prelude
import AFTD.Kb.Tcs.IsRHuedColoring
import AFTD.Kb.Tcs.IsWitnessSystem
import AFTD.Kb.Tcs.WitnessAuxiliaryGraph

/-!
# exists_witness_system_of_r_hued_coloring

Topic: graphs   Node: a38739fb12ce

Provenance: helper lemma. arXiv:2612.46373 Proposition 2.2 (2)

For every (k,r)-coloring c of a finite simple graph G, there exists a witness system W : V → Finset V of G with parameter r such that c assigns distinct colors to any two adjacent vertices in the witness auxiliary graph Q_W.
-/

lemma exists_witness_system_of_r_hued_coloring_helper
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) (m : ℕ) (hm : m ≤ (s.image f).card) :
    ∃ W : Finset α, W ⊆ s ∧ W.card = m ∧ ∀ u ∈ W, ∀ v ∈ W, f u = f v → u = v := by
  obtain ⟨C', hC'_sub, hC'_card⟩ := Finset.le_card_iff_exists_subset_card.mp hm
  have h_choice : ∀ x : C', ∃ a ∈ s, f a = x.1 := by
    intro ⟨b, hb⟩
    exact Finset.mem_image.mp (hC'_sub hb)
  choose g hg_mem hg_eq using h_choice
  refine ⟨Finset.image g Finset.univ, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hu
    exact hg_mem x
  · rw [Finset.card_image_of_injective]
    · simp [hC'_card]
    · intro x y hxy
      ext
      have h1 := hg_eq x
      have h2 := hg_eq y
      rw [← h1, ← h2, hxy]
  · intro u hu v hv heq
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hv
    have h1 := hg_eq x
    have h2 := hg_eq y
    have hxy : x = y := by
      ext
      rw [← h1, heq, h2]
    rw [hxy]

/-- Every (k,r)-coloring of G is a proper k-coloring of Q_W for some witness system W. -/
theorem exists_witness_system_of_r_hued_coloring
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) {k : ℕ} (c : G.Coloring (Fin k)) (hc : is_r_hued_coloring G r c) :
    ∃ (W : V → Finset V) (hW : is_witness_system G r W),
      ∀ {u v : V}, (witness_auxiliary_graph G W).Adj u v → c u ≠ c v := by
  have h_W : ∀ v : V, ∃ W_v : Finset V,
      W_v ⊆ G.neighborFinset v ∧
      W_v.card = min (G.degree v) r ∧
      ∀ x ∈ W_v, ∀ y ∈ W_v, c x = c y → x = y := by
    intro v
    exact exists_witness_system_of_r_hued_coloring_helper
      (G.neighborFinset v) c (min (G.degree v) r) (hc v)
  choose W hW_sub hW_card hW_inj using h_W
  have hW : is_witness_system G r W := ⟨hW_sub, hW_card⟩
  refine ⟨W, hW, ?_⟩
  intro u v hadj
  obtain ⟨hne, h_or⟩ := hadj
  rcases h_or with hG | ⟨w, hu, hv⟩
  · exact c.valid hG
  · intro heq
    exact hne (hW_inj w u hu v hv heq)
