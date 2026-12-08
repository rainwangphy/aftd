import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanTwoVacancyPayers
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanDeepFreeWindowDescents

/-!
# recaman_rigid_peeling_property

Topic: combinatorics   Node: 6c34a5869cda

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§3 and 7.

Every other deep target retains two distinct free descents after all first descents of two-vacancy deep windows are simultaneously assigned.
-/

noncomputable def recaman_rigid_peeling_property : Prop :=
  ∀ (N : ℕ) (u : Fin (N+1) → ℤ), finite_walk N u →
    ∀ t∈finite_walk_witnessed_up_steps u \ recaman_shallow_witness_targets u,
      3≤(recaman_deep_free_window_descents u t).card →
      2≤((recaman_deep_free_window_descents u t) \ recaman_two_vacancy_payers u).card
