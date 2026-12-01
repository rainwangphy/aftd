import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHolePureAvoidanceDoesNotForceIndependentTriple
import AFTD.Kb.Tcs.PkFreeSixHolePureAvoidanceAndDeploymentSafetyDoNotForceIndependentTriple
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.CopWinFromGuardedRegionWithInducedPrefix
import AFTD.Kb.Tcs.CopsCanWinFrom

/-!
# pk_free_six_pure_avoidance_counterexamples_original_blocks_win_in_two_moves

Topic: graphs   Node: 351e5bec7334

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1, experiments 46405, 46416 and 46766.

In the recorded 15-vertex and 16-vertex pure-avoidance counterexamples, three consecutive cycle cops can capture the original far robber by their second move. In the first graph they deploy to three pure gates. In the second they deploy to two gates and one cycle site.
-/

theorem pk_free_six_pure_avoidance_counterexamples_original_blocks_win_in_two_moves :
    ((∀ i : Fin 3, (![3,4,5] i : Fin 15)=![7,9,12] i ∨ IN1357ClosureCounter.graph.Adj (![3,4,5] i) (![7,9,12] i)) ∧
      (∀ z, (z=6 ∨ IN1357ClosureCounter.graph.Adj 6 z) → Op606Train.covered IN1357ClosureCounter.graph ![7,9,12] z) ∧
      CopsCanWinFrom IN1357ClosureCounter.graph 3 ![3,4,5] 6) ∧
    ((∀ i : Fin 3, (![3,4,5] i : Fin 16)=![7,11,0] i ∨ IN1357DeploymentCounter.graph.Adj (![3,4,5] i) (![7,11,0] i)) ∧
      (∀ z, (z=6 ∨ IN1357DeploymentCounter.graph.Adj 6 z) → Op606Train.covered IN1357DeploymentCounter.graph ![7,11,0] z) ∧
      CopsCanWinFrom IN1357DeploymentCounter.graph 3 ![3,4,5] 6) := by
  constructor
  · have legal : ∀ i : Fin 3, (![3,4,5] i : Fin 15)=![7,9,12] i ∨ IN1357ClosureCounter.graph.Adj (![3,4,5] i) (![7,9,12] i) := by decide
    have safe : ∀ z, (z=6 ∨ IN1357ClosureCounter.graph.Adj 6 z) → Op606Train.covered IN1357ClosureCounter.graph ![7,9,12] z := by
      unfold Op606Train.covered
      decide
    exact ⟨legal,safe,CopsCanWinFrom.step _ _ ![7,9,12] (fun i => (legal i).imp Eq.symm id)
      (fun z hz => Op606Rotation.covered_win (safe z hz))⟩
  · have legal : ∀ i : Fin 3, (![3,4,5] i : Fin 16)=![7,11,0] i ∨ IN1357DeploymentCounter.graph.Adj (![3,4,5] i) (![7,11,0] i) := by decide
    have safe : ∀ z, (z=6 ∨ IN1357DeploymentCounter.graph.Adj 6 z) → Op606Train.covered IN1357DeploymentCounter.graph ![7,11,0] z := by
      unfold Op606Train.covered
      decide
    exact ⟨legal,safe,CopsCanWinFrom.step _ _ ![7,11,0] (fun i => (legal i).imp Eq.symm id)
      (fun z hz => Op606Rotation.covered_win (safe z hz))⟩
