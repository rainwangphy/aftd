import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanTwoVacancyPayers
import AFTD.Kb.Tcs.RecamanDeepFreeWindowDescents
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps

/-!
# recaman_after_peeling_pair_property

Topic: combinatorics   Node: 0bd42b3cadbb

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The first simultaneous deletion and its residual windows are internal reductions.

After reserving all first free descents of two-free-descent windows, any two distinct original larger deep windows have at least three remaining free descents together.
-/

noncomputable def recaman_after_peeling_pair_property : Prop :=
  ∀ (N : ℕ) (u : Fin (N+1) → ℤ), finite_walk N u →
    let T := finite_walk_witnessed_up_steps u \ recaman_shallow_witness_targets u
    let A := recaman_deep_free_window_descents u
    ∀ a∈T, ∀ b∈T, a≠b → 3≤(A a).card → 3≤(A b).card →
      3≤((A a ∪ A b) \ recaman_two_vacancy_payers u).card
