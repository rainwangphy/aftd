import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanDeepFreeWindowDescents
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps

/-!
# recaman_two_vacancy_payers

Topic: combinatorics   Node: cea499bbb59e

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§3 and 7.

The set of first free descents of all deep latest windows having exactly two free descents.
-/

noncomputable def recaman_two_vacancy_payers {N : ℕ} (u : Fin (N+1) → ℤ) : Finset (Fin N) := by
  classical
  let A := recaman_deep_free_window_descents u
  let T := finite_walk_witnessed_up_steps u \ recaman_shallow_witness_targets u
  exact (T.filter (fun t => (A t).card=2)).biUnion (fun t =>
    if h : (A t).Nonempty then {(A t).min' h} else ∅)
