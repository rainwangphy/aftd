import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanDeepFreeWindowDescents
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets

/-!
# recaman_two_deep_window_expansion_property

Topic: combinatorics   Node: 247ee16dc37e

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §§5, 7 and 9. Strict expansion of deep witness intervals after the canonical shallow matching.

Any two distinct deep witnessed rises have at least three distinct unreserved descents in the union of their latest witness intervals.
-/

noncomputable def recaman_two_deep_window_expansion_property : Prop := by
  classical
  exact ∀ (N : ℕ) (u : Fin (N+1) → ℤ), finite_walk N u → ∀ a b : Fin N, a≠b →
    a∈finite_walk_witnessed_up_steps u → b∈finite_walk_witnessed_up_steps u →
    a∉recaman_shallow_witness_targets u → b∉recaman_shallow_witness_targets u →
    3≤(recaman_deep_free_window_descents u a ∪ recaman_deep_free_window_descents u b).card
