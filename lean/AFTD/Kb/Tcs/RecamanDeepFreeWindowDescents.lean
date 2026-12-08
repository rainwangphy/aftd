import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment

/-!
# recaman_deep_free_window_descents

Topic: combinatorics   Node: 923eba657741

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §§5, 7 and 9. Strict expansion of deep witness intervals after the canonical shallow matching.

The unreserved descents before a target and at or after each of its witness starts.
-/

noncomputable def recaman_deep_free_window_descents {N : ℕ} (u : Fin (N+1) → ℤ) (t : Fin N) : Finset (Fin N) := by
  classical
  exact ((finite_walk_down_steps u) \ (recaman_shallow_witness_targets u).image (recaman_shallow_area_assignment u)).filter (fun d => d<t ∧ ∀ s, finite_walk_witness u s t → s≤d.castSucc)
