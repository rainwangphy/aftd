import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanDeepPeelingStep
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.RecamanDeepFreeWindowDescents

/-!
# recaman_deep_peeling_round

Topic: combinatorics   Node: facfddc118c4

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, sections 3 and 7. Iterated assignments and their invariant are internal reductions.

Starting from all deep witnessed rises and no deep assignments, repeat the simultaneous two-descent assignment operation a specified number of times. The pair records remaining targets and all descents used in preceding rounds.
-/

noncomputable def recaman_deep_peeling_round {N : ℕ} (u : Fin (N+1) → ℤ) :
    ℕ → Finset (Fin N) × Finset (Fin N) := Nat.rec (finite_walk_witnessed_up_steps u \ recaman_shallow_witness_targets u, ∅) (fun _ q => recaman_deep_peeling_step (recaman_deep_free_window_descents u) q)
