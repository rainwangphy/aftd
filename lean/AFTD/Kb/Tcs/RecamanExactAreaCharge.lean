import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanLevelArea

/-!
# recaman_exact_area_charge

Topic: combinatorics   Node: 30ffa24ea5a6

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The cumulative height label is from the source.

A descent from one level below a target, after every witness start and before the target, carrying the area label required by the target.
-/

def recaman_exact_area_charge {N : ℕ} (u : Fin (N+1) → ℤ) (t d : Fin N) : Prop :=
  d ∈ finite_walk_down_steps u ∧ u d.castSucc = u t.castSucc-1 ∧ d<t ∧
  (∀ s, finite_walk_witness u s t → s ≤ d.castSucc) ∧
  recaman_level_area u (u t.castSucc-1) d.castSucc =
    recaman_level_area u (u t.castSucc-1) t.castSucc+1
