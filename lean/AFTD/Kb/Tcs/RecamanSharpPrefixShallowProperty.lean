import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets

/-!
# recaman_sharp_prefix_shallow_property

Topic: combinatorics   Node: bf0b95caa054

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The cumulative height label is from the source.

Whenever the counts of earlier witnessed rises and earlier descents are equal, every one of those earlier witnessed rises has a shallow shortest witness window.
-/

noncomputable def recaman_sharp_prefix_shallow_property : Prop := by
  classical
  exact ∀ (N : ℕ) (u : Fin (N+1) → ℤ), u 0 = 0 → finite_walk N u →
    ∀ t : Fin N,
      ((finite_walk_witnessed_up_steps u).filter (fun i => i<t)).card =
      ((finite_walk_down_steps u).filter (fun i => i<t)).card →
      (finite_walk_witnessed_up_steps u).filter (fun i => i<t) ⊆ recaman_shallow_witness_targets u
