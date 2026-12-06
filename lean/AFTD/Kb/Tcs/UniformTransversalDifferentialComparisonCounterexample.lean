import AFTD.Prelude
import AFTD.Tactic.NumBounds
import AFTD.Kb.Tcs.UniformTransversalOrdinaryTraceBalancingCounterexample

/-!
# uniform_transversal_differential_comparison_counterexample

Topic: combinatorics   Node: b2826f428a3a

Provenance: original. Related work: ArXiv:2612.00371v1, Conjecture 8.2; the counterexample concerns an intermediate approach, not that conjecture.

For the explicit three-row family differentialFamily on Fin 5, private_minima has seven members, all of size two, whose union is the whole ground set; each color belongs to two rows except color 4, which belongs to one. Its rational normalization-3 private weight is 7/9 and responsibleTotal is 34. Writing h=1-exp(-1), the strict inequality 4(1/h-1)/3+34/21 < 2+(1-h)/h holds, refuting the proposed averaged differential comparison on this family.
-/

open Finset TransversalTwoBlock
open scoped Classical
namespace HarvestCounterexamples
def differentialFamily : Finset (Finset (Fin 5)) := {{1,2,4},{0,2,3},{0,1,3}}
def responsible (F : Finset (Finset (Fin 5))) (T : Finset (Fin 5)) : Finset (Fin 5) :=
  T.biUnion (fun x => (univ : Finset (Fin 5)).filter (fun y => ∀ E ∈ F, T ∩ E = {x} → y ∈ E))
def responsibleTotal (F : Finset (Finset (Fin 5))) : ℕ :=
  ∑ T ∈ private_minima F, (responsible F T).card

theorem differential_failure :
    (private_minima differentialFamily).card = 7 ∧
    (∀ T ∈ private_minima differentialFamily, T.card = 2) ∧
    (private_minima differentialFamily).biUnion id = univ ∧
    (∀ c : Fin 5, (differentialFamily.filter (fun E => c ∈ E)).card = if c = 4 then 1 else 2) ∧
    private_weight 3 differentialFamily = 7/9 ∧
    responsibleTotal differentialFamily = 34 ∧
    let h := 1 - Real.exp (-1)
    (4 * (1/h - 1))/3 + 34/21 < 2 + (1-h)/h := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  dsimp only
  num_ineq
end HarvestCounterexamples

open Finset HarvestCounterexamples in
open scoped Classical in
theorem uniform_transversal_differential_comparison_counterexample :
    (private_minima differentialFamily).card = 7 ∧
    (∀ T ∈ private_minima differentialFamily, T.card = 2) ∧
    (private_minima differentialFamily).biUnion id = univ ∧
    (∀ c : Fin 5, (differentialFamily.filter (fun E => c ∈ E)).card = if c = 4 then 1 else 2) ∧
    private_weight 3 differentialFamily = 7/9 ∧
    responsibleTotal differentialFamily = 34 ∧
    let h := 1 - Real.exp (-1)
    (4 * (1/h - 1))/3 + 34/21 < 2 + (1-h)/h := by exact HarvestCounterexamples.differential_failure
