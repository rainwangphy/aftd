import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets

/-!
# recaman_deep_residual_matching_property

Topic: combinatorics   Node: df7907c6cbe6

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The cumulative height label is from the source.

After reserving the canonical shallow charges, the remaining witnessed rises inject into unreserved descents in their shortest windows within one height unit of the target.
-/

noncomputable def recaman_deep_residual_matching_property : Prop := by
  classical
  exact ∀ (N : ℕ) (u : Fin (N+1) → ℤ), u 0 = 0 → finite_walk N u →
    let shallow := recaman_shallow_witness_targets u
    let deep := finite_walk_witnessed_up_steps u \ shallow
    let free := finite_walk_down_steps u \ shallow.image (recaman_shallow_area_assignment u)
    ∃ g : Fin N → Fin N, Set.InjOn g (deep : Set (Fin N)) ∧
      ∀ t ∈ deep, g t ∈ free ∧ g t < t ∧ |u (g t).castSucc-u t.castSucc| ≤ 1 ∧
        ∀ s, finite_walk_witness u s t → s ≤ (g t).castSucc
