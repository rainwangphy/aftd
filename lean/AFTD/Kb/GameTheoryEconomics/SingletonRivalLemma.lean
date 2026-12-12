import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare

/-!
# singleton_rival_lemma

Topic: fair_division   Node: 473d66716316

Provenance: helper lemma. Supporting lemma for PR-2551 (arXiv:2612.14349, Lemma 1 as used in the proof of Theorem 1).

For a monotone valuation v on subsets of Fin m and bundles U, V with |V| ≤ 1, the pairwise maximin share of U ∪ V is at most v(U): a rival holding at most one good is never envied in the PMMS sense.
-/

theorem singleton_rival_lemma {m : ℕ} (v : Finset (Fin m) → ℝ) (hv : Monotone v)
    (U V : Finset (Fin m)) (hV : V.card ≤ 1) :
    pairwise_maximin_share v (U ∪ V) ≤ v U := by
  rw [pairwise_maximin_share]
  haveI : Nonempty { T : Finset (Fin m) // T ⊆ U ∪ V } :=
    ⟨⟨∅, Finset.empty_subset _⟩⟩
  apply ciSup_le
  intro T
  have hTUor : ((T : Finset (Fin m)) ⊆ U) ∨ (((U ∪ V) \ (T : Finset (Fin m))) ⊆ U) := by
    by_cases h : (T : Finset (Fin m)) ⊆ U
    · exact Or.inl h
    · obtain ⟨x, hxT, hxU⟩ := Finset.not_subset.mp h
      have hxV : x ∈ V := by
        rcases Finset.mem_union.mp (T.2 hxT) with h' | h'
        · exact absurd h' hxU
        · exact h'
      refine Or.inr ?_
      intro y hy
      rw [Finset.mem_sdiff] at hy
      obtain ⟨hyS, hyT⟩ := hy
      rcases Finset.mem_union.mp hyS with hyU | hyV
      · exact hyU
      · exfalso
        have hxy : x = y := Finset.card_le_one.mp hV x hxV y hyV
        rw [hxy] at hxT
        exact hyT hxT
  rcases hTUor with h | h
  · calc min (v (T : Finset (Fin m))) (v ((U ∪ V) \ (T : Finset (Fin m))))
        ≤ v (T : Finset (Fin m)) := min_le_left _ _
      _ ≤ v U := hv h
  · calc min (v (T : Finset (Fin m))) (v ((U ∪ V) \ (T : Finset (Fin m))))
        ≤ v ((U ∪ V) \ (T : Finset (Fin m))) := min_le_right _ _
      _ ≤ v U := hv h
