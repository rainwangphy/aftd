import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsOutcastCondorcetChoice

/-!
# condorcet_outcast_choice_of_le_three

Topic: social_choice   Node: 333f467fe5c3

Provenance: helper lemma. OP-4071

For any natural numbers n and m with m ≤ 3 and any election profile P : Fin n → Equiv.Perm (Fin m), there exists an outcast Condorcet choice function W : Finset (Fin m) → Finset (Fin m) satisfying is_outcast_condorcet_choice P W.
-/

/-- Every election with at most 3 candidates admits an outcast Condorcet choice function via the identity function. -/
theorem condorcet_outcast_choice_of_le_three (n m : ℕ) (P : Fin n → Equiv.Perm (Fin m))
    (hm : m ≤ 3) :
    ∃ W : Finset (Fin m) → Finset (Fin m), is_outcast_condorcet_choice P W := by
  use id
  dsimp [is_outcast_condorcet_choice]
  refine ⟨fun A hA => ⟨subset_rfl, ?_, ?_⟩, fun A B h1 h2 => le_antisymm h2 h1⟩
  · have : A.card ≤ 3 := (Finset.card_le_univ A).trans (by simpa using hm)
    rw [min_eq_right this]
  · intro a ha
    simp at ha
