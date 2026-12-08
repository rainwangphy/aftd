import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanLocalShallowChargeDensity
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment

/-!
# recaman_witness_lag_local_shallow_charge_bound

Topic: combinatorics   Node: ef928f87b8e3

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §§5, 7 and 9.

A witness has lag at most 12 plus 13 times the number of globally unreserved descents in its interval.
-/

theorem recaman_witness_lag_local_shallow_charge_bound {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (s : Fin (N+1)) (t : Fin N) (w : finite_walk_witness u s t) :
    t.val-s.val ≤ 12+13*(((finite_walk_down_steps u) \ (recaman_shallow_witness_targets u).image (recaman_shallow_area_assignment u)).filter
      (fun d : Fin N => s≤ d.castSucc ∧ d< t)).card := by
  have cap := recaman_witness_lag_bound_unreserved_descents u hu s t w
  have c := recaman_interval_unreserved_descent_count u s t.castSucc w.1.le
  simpa only [Fin.val_castSucc,Fin.castSucc_lt_castSucc_iff] using c ▸ cap
