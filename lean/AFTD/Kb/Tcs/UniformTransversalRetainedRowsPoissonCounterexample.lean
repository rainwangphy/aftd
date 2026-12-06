import AFTD.Prelude
import AFTD.Tactic.NumBounds
import AFTD.Kb.Tcs.UniformTransversalOrdinaryTraceBalancingCounterexample
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight

/-!
# uniform_transversal_retained_rows_poisson_counterexample

Topic: combinatorics   Node: 32585468e9e5

Provenance: original. Related work: ArXiv:2612.00371v1, Conjecture 8.2; the counterexample concerns an intermediate approach, not that conjecture.

For the explicit six-row family coverageFamily and the three selected rows in coverEvent, the minimal-transversal weight at normalization 3 is 121/243. The independent Poisson-marking probability coverProbability of hitting all three selected rows is 1-3u^3+3u^4-u^5, where u=exp(-1/3), and this probability is strictly greater than the weight. Thus this particular retained-row comparison fails.
-/

open Finset TransversalTwoBlock
open scoped Classical
namespace HarvestCounterexamples
def coverageFamily : Finset (Finset (Fin 10)) :=
  {{2,4,6},{0,7,9},{3,5,8},{4,6,9},{1,3,7},{0,4,6}}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem coverage_weight : uniform_minimal_transversal_weight 3 coverageFamily = 121/243 := by
  have h : private_weight 3 coverageFamily = 121/243 := by decide +kernel
  rw [←private_weight_cast,h]
  norm_num

def visible : Finset (Fin 10) := {0,2,4,6,9}
def coverEvent (Q : Finset (Fin 10)) : Prop :=
  (Q ∩ ({2,4,6} : Finset (Fin 10))).Nonempty ∧
  (Q ∩ ({4,6,9} : Finset (Fin 10))).Nonempty ∧
  (Q ∩ ({0,4,6} : Finset (Fin 10))).Nonempty
noncomputable def coverProbability : ℝ :=
  TransversalLeaf.marking 3 visible (fun Q => if coverEvent Q then 1 else 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem coverage_probability :
    coverProbability = 1 - 3 * (Real.exp (-(1/3 : ℝ)))^3 +
      3 * (Real.exp (-(1/3 : ℝ)))^4 - (Real.exp (-(1/3 : ℝ)))^5 := by
  classical
  have hp : visible.powerset = {∅,{0},{2},{4},{6},{9},{0,2},{0,4},{0,6},{0,9},{2,4},{2,6},{2,9},{4,6},{4,9},{6,9},{0,2,4},{0,2,6},{0,2,9},{0,4,6},{0,4,9},{0,6,9},{2,4,6},{2,4,9},{2,6,9},{4,6,9},{0,2,4,6},{0,2,4,9},{0,2,6,9},{0,4,6,9},{2,4,6,9},{0,2,4,6,9}} := by decide +kernel
  unfold coverProbability TransversalLeaf.marking
  rw [hp]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  have hv : visible.card = 5 := by decide +kernel
  have hc0 : (∅ : Finset (Fin 10)).card = 0 := by decide +kernel
  have he0 : ¬ coverEvent (∅ : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc1 : ({0} : Finset (Fin 10)).card = 1 := by decide +kernel
  have he1 : ¬ coverEvent ({0} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc2 : ({2} : Finset (Fin 10)).card = 1 := by decide +kernel
  have he2 : ¬ coverEvent ({2} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc3 : ({4} : Finset (Fin 10)).card = 1 := by decide +kernel
  have he3 : coverEvent ({4} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc4 : ({6} : Finset (Fin 10)).card = 1 := by decide +kernel
  have he4 : coverEvent ({6} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc5 : ({9} : Finset (Fin 10)).card = 1 := by decide +kernel
  have he5 : ¬ coverEvent ({9} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc6 : ({0,2} : Finset (Fin 10)).card = 2 := by decide +kernel
  have he6 : ¬ coverEvent ({0,2} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc7 : ({0,4} : Finset (Fin 10)).card = 2 := by decide +kernel
  have he7 : coverEvent ({0,4} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc8 : ({0,6} : Finset (Fin 10)).card = 2 := by decide +kernel
  have he8 : coverEvent ({0,6} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc9 : ({0,9} : Finset (Fin 10)).card = 2 := by decide +kernel
  have he9 : ¬ coverEvent ({0,9} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc10 : ({2,4} : Finset (Fin 10)).card = 2 := by decide +kernel
  have he10 : coverEvent ({2,4} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc11 : ({2,6} : Finset (Fin 10)).card = 2 := by decide +kernel
  have he11 : coverEvent ({2,6} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc12 : ({2,9} : Finset (Fin 10)).card = 2 := by decide +kernel
  have he12 : ¬ coverEvent ({2,9} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc13 : ({4,6} : Finset (Fin 10)).card = 2 := by decide +kernel
  have he13 : coverEvent ({4,6} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc14 : ({4,9} : Finset (Fin 10)).card = 2 := by decide +kernel
  have he14 : coverEvent ({4,9} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc15 : ({6,9} : Finset (Fin 10)).card = 2 := by decide +kernel
  have he15 : coverEvent ({6,9} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc16 : ({0,2,4} : Finset (Fin 10)).card = 3 := by decide +kernel
  have he16 : coverEvent ({0,2,4} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc17 : ({0,2,6} : Finset (Fin 10)).card = 3 := by decide +kernel
  have he17 : coverEvent ({0,2,6} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc18 : ({0,2,9} : Finset (Fin 10)).card = 3 := by decide +kernel
  have he18 : coverEvent ({0,2,9} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc19 : ({0,4,6} : Finset (Fin 10)).card = 3 := by decide +kernel
  have he19 : coverEvent ({0,4,6} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc20 : ({0,4,9} : Finset (Fin 10)).card = 3 := by decide +kernel
  have he20 : coverEvent ({0,4,9} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc21 : ({0,6,9} : Finset (Fin 10)).card = 3 := by decide +kernel
  have he21 : coverEvent ({0,6,9} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc22 : ({2,4,6} : Finset (Fin 10)).card = 3 := by decide +kernel
  have he22 : coverEvent ({2,4,6} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc23 : ({2,4,9} : Finset (Fin 10)).card = 3 := by decide +kernel
  have he23 : coverEvent ({2,4,9} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc24 : ({2,6,9} : Finset (Fin 10)).card = 3 := by decide +kernel
  have he24 : coverEvent ({2,6,9} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc25 : ({4,6,9} : Finset (Fin 10)).card = 3 := by decide +kernel
  have he25 : coverEvent ({4,6,9} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc26 : ({0,2,4,6} : Finset (Fin 10)).card = 4 := by decide +kernel
  have he26 : coverEvent ({0,2,4,6} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc27 : ({0,2,4,9} : Finset (Fin 10)).card = 4 := by decide +kernel
  have he27 : coverEvent ({0,2,4,9} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc28 : ({0,2,6,9} : Finset (Fin 10)).card = 4 := by decide +kernel
  have he28 : coverEvent ({0,2,6,9} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc29 : ({0,4,6,9} : Finset (Fin 10)).card = 4 := by decide +kernel
  have he29 : coverEvent ({0,4,6,9} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc30 : ({2,4,6,9} : Finset (Fin 10)).card = 4 := by decide +kernel
  have he30 : coverEvent ({2,4,6,9} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  have hc31 : ({0,2,4,6,9} : Finset (Fin 10)).card = 5 := by decide +kernel
  have he31 : coverEvent ({0,2,4,6,9} : Finset (Fin 10)) := by unfold coverEvent; decide +kernel
  simp only [hv, hc0, he0, hc1, he1, hc2, he2, hc3, he3, hc4, he4, hc5, he5, hc6, he6, hc7, he7, hc8, he8, hc9, he9, hc10, he10, hc11, he11, hc12, he12, hc13, he13, hc14, he14, hc15, he15, hc16, he16, hc17, he17, hc18, he18, hc19, he19, hc20, he20, hc21, he21, hc22, he22, hc23, he23, hc24, he24, hc25, he25, hc26, he26, hc27, he27, hc28, he28, hc29, he29, hc30, he30, hc31, he31, if_true, if_false, Nat.reduceSub, pow_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
  ring

theorem coverage_failure : uniform_minimal_transversal_weight 3 coverageFamily < coverProbability := by
  rw [coverage_weight,coverage_probability]
  num_ineq
end HarvestCounterexamples

open Finset HarvestCounterexamples in
open scoped Classical in
theorem uniform_transversal_retained_rows_poisson_counterexample :
    uniform_minimal_transversal_weight 3 coverageFamily = 121/243 ∧
    coverProbability = 1 - 3 * (Real.exp (-(1/3 : ℝ)))^3 +
      3 * (Real.exp (-(1/3 : ℝ)))^4 - (Real.exp (-(1/3 : ℝ)))^5 ∧
    uniform_minimal_transversal_weight 3 coverageFamily < coverProbability := by exact ⟨HarvestCounterexamples.coverage_weight, HarvestCounterexamples.coverage_probability, HarvestCounterexamples.coverage_failure⟩
