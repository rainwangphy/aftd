import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanSameHeightOneSidedCountCounterexample
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps

/-!
# recaman_same_height_one_sided_matching_false

Topic: combinatorics   Node: 6b2022c5cf97

Provenance: helper lemma.

The one-sided fixed-height shortest-window matching statement is false.
-/

theorem recaman_same_height_one_sided_matching_false :
    ¬ (∀ (N : ℕ) (u : Fin (N+1) → ℤ), finite_walk N u →
      ∀ (q : ℤ) (S : Finset (Fin N)), S ⊆ finite_walk_witnessed_up_steps u →
      (∀ t ∈ S, u t.castSucc = q) →
      ∃ f : Fin N → Fin N, Set.InjOn f (S : Set (Fin N)) ∧
        ∀ t ∈ S, f t ∈ finite_walk_down_steps u ∧ f t < t ∧
          q - 1 ≤ u (f t).castSucc ∧ u (f t).castSucc ≤ q ∧
          ∀ s : Fin (N+1), finite_walk_witness u s t → s ≤ (f t).castSucc) := by
  intro h
  obtain ⟨N, u, S, q, _, hu, hS, hq, hcard⟩ := recaman_same_height_one_sided_count_counterexample
  obtain ⟨f, hinj, hf⟩ := h N u hu q S hS hq
  have hle : S.card ≤ ((finite_walk_down_steps u).filter
      (fun j => q - 1 ≤ u j.castSucc ∧ u j.castSucc ≤ q)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro t ht
      obtain ⟨hd, _, hlo, hhi, _⟩ := hf t ht
      exact Finset.mem_filter.mpr ⟨hd, hlo, hhi⟩
    · exact hinj
  omega
