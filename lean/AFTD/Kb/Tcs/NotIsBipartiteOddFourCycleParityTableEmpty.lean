import AFTD.Prelude
import AFTD.Kb.Tcs.IsBipartiteOddFourCycleParityTable

/-!
# not_isBipartiteOddFourCycleParityTable_empty

Topic: graphs   Node: f59b30c04303

Provenance: helper lemma. arXiv:2611.21516

For m, n ≥ 3, the empty set is not a valid bipartite odd four-cycle parity table because every 3-by-3 block must have an odd number of marked four-cycles while the empty set contains zero.
-/

/-- The empty set is not a valid bipartite odd four-cycle parity table for m, n >= 3. -/
theorem not_isBipartiteOddFourCycleParityTable_empty (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ¬ IsBipartiteOddFourCycleParityTable m n ∅ := by
  rintro ⟨-, hodd⟩
  have hm' : 3 ≤ (Finset.univ : Finset (Fin m)).card := by simpa using hm
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hm'
  have hn' : 3 ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hn
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hn'
  have hS : S ∈ (Finset.univ : Finset (Fin m)).powersetCard 3 := by
    rw [Finset.mem_powersetCard]
    exact ⟨hSsub, hScard⟩
  have hT : T ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 := by
    rw [Finset.mem_powersetCard]
    exact ⟨hTsub, hTcard⟩
  have ho := hodd S hS T hT
  simpa using ho
