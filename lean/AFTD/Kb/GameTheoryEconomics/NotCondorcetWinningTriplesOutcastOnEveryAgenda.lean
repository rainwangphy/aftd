import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsOutcastCondorcetChoice
import AFTD.Kb.GameTheoryEconomics.NotCondorcetDimensionLeThree
import AFTD.Kb.GameTheoryEconomics.CondorcetDimensionLeThreeOfOutcast
import AFTD.Kb.GameTheoryEconomics.IsCondorcetWinningSet

/-!
# not_condorcet_winning_triples_outcast_on_every_agenda

Topic: social_choice   Node: f880529f485a

Provenance: original. Related work: Refutes OP-4071 (AFTD's own question); follows from the counterexample to OP-19 after hexagon:2611.00898v1

It is not true that every election profile with at least one voter admits an outcast Condorcet choice function: there are numbers n > 0 and m and a profile P of n voters with strict rankings of m candidates for which no choice function W on menus satisfies is_outcast_condorcet_choice P W.
-/

theorem not_condorcet_winning_triples_outcast_on_every_agenda :
    ¬ ∀ (n m : ℕ) (P : Fin n → Equiv.Perm (Fin m)), 0 < n →
      ∃ W : Finset (Fin m) → Finset (Fin m), is_outcast_condorcet_choice P W := by
  intro h
  refine not_condorcet_dimension_le_three fun n m P hn => ?_
  obtain ⟨W, hW⟩ := h n m P hn
  exact condorcet_dimension_le_three_of_outcast P W hW
