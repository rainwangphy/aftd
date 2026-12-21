import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsOutcastCondorcetChoice
import AFTD.Kb.GameTheoryEconomics.IsCondorcetWinningSet

/-!
# condorcet_dimension_le_three_of_outcast

Topic: social_choice   Node: 9db80c20653d

Provenance: helper lemma. OP-4071

If an election profile P : Fin n → Equiv.Perm (Fin m) admits an outcast Condorcet choice function W : Finset (Fin m) → Finset (Fin m) satisfying is_outcast_condorcet_choice P W, then there exists a Condorcet winning set S : Finset (Fin m) of size at most 3 satisfying is_condorcet_winning_set P S.
-/

/-- An outcast Condorcet choice function evaluated on the full candidate set yields a Condorcet winning set of size at most 3. -/
theorem condorcet_dimension_le_three_of_outcast {n m : ℕ} (P : Fin n → Equiv.Perm (Fin m))
    (W : Finset (Fin m) → Finset (Fin m)) (hW : is_outcast_condorcet_choice P W) :
    ∃ S : Finset (Fin m), S.card ≤ 3 ∧ is_condorcet_winning_set P S := by
  by_cases h : Nonempty (Fin m)
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty_iff.mpr h
    rcases hW.1 Finset.univ hne with ⟨hsub, hcard, hcond⟩
    use W Finset.univ
    refine ⟨?_, ?_⟩
    · rw [hcard]
      exact min_le_left 3 _
    · intro a ha
      have ha_mem : a ∈ Finset.univ \ W Finset.univ := by
        rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_univ a, ha⟩
      exact hcond a ha_mem
  · use ∅
    refine ⟨by simp, ?_⟩
    intro a _
    exact (h ⟨a⟩).elim
