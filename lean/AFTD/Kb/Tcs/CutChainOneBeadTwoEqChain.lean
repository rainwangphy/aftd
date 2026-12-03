import AFTD.Prelude
import AFTD.Kb.Tcs.CutChainOneAntipodalBead
import AFTD.Kb.Tcs.CutChainGraph

/-!
# cut_chain_one_bead_two_eq_chain

Topic: graphs   Node: 2759bd6531b8

Provenance: helper lemma. The size-two block case of the one-bead construction used in the path reduction for arXiv:2612.00029, Conjecture 1.

When p identifies a spine edge, a one-bead graph with block size two equals the corresponding cut chain graph on the same indexed vertex set.
-/

theorem cut_chain_one_bead_two_eq_chain (n c a b p : ℕ) (hp : p+1 < c) :
    cut_chain_one_antipodal_bead n c a b 2 p = cut_chain_graph n c a b := by
  ext u v
  simp only [cut_chain_one_antipodal_bead, cut_chain_graph, SimpleGraph.fromRel_adj, Fin.exists_fin_two]
  norm_num
  intro hne
  constructor
  · intro h
    cases h with
    | inl h1 =>
      rcases h1 with (hA | hB | hC | hD1 | hD2)
      · left; left; exact ⟨hA.1, hA.2.1⟩
      · left; right; left; exact hB
      · left; right; right; exact hC
      · left; left; refine ⟨?_, ?_⟩
        · rw [hD1.1, hD1.2]
        · rw [hD1.2]; exact hp
      · right; left; refine ⟨?_, ?_⟩
        · rw [hD2.1, hD2.2]
        · rw [hD2.1]; exact hp
    | inr h2 =>
      rcases h2 with (hA | hB | hC | hD1 | hD2)
      · right; left; exact ⟨hA.1, hA.2.1⟩
      · right; right; left; exact hB
      · right; right; right; exact hC
      · right; left; refine ⟨?_, ?_⟩
        · rw [hD1.1, hD1.2]
        · rw [hD1.2]; exact hp
      · left; left; refine ⟨?_, ?_⟩
        · rw [hD2.1, hD2.2]
        · rw [hD2.1]; exact hp
  · intro h
    cases h with
    | inl h1 =>
      rcases h1 with (hA | hB | hC)
      · by_cases hup : ↑u = p
        · left; right; right; right; left
          exact ⟨hup, by rw [← hA.1, hup]⟩
        · left; left
          exact ⟨hA.1, hA.2, hup⟩
      · left; right; left; exact hB
      · left; right; right; left; exact hC
    | inr h2 =>
      rcases h2 with (hA | hB | hC)
      · by_cases hvp : ↑v = p
        · right; right; right; right; left
          exact ⟨hvp, by rw [← hA.1, hvp]⟩
        · right; left
          exact ⟨hA.1, hA.2, hvp⟩
      · right; right; left; exact hB
      · right; right; right; left; exact hC
