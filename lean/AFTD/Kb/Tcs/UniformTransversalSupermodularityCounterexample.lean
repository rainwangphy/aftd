import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalOrdinaryTraceBalancingCounterexample
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight

/-!
# uniform_transversal_supermodularity_counterexample

Topic: combinatorics   Node: 425663f31f48

Provenance: original. Related work: ArXiv:2612.00371v1, Conjecture 8.2; the counterexample concerns an intermediate approach, not that conjecture.

For e1={0,1} and e2={1,2} on Fin 3, the normalization-2 minimal-transversal weights of the empty family and of each singleton family are 1, while the weight of {e1,e2} is 3/4. Thus both the additive and multiplicative supermodularity inequalities fail for this square.
-/

open Finset TransversalTwoBlock
open scoped Classical
namespace HarvestCounterexamples
def e1 : Finset (Fin 3) := {0, 1}
def e2 : Finset (Fin 3) := {1, 2}

theorem supermodular_failure :
    uniform_minimal_transversal_weight 2 (∅ : Finset (Finset (Fin 3))) = 1 ∧
    uniform_minimal_transversal_weight 2 {e1} = 1 ∧
    uniform_minimal_transversal_weight 2 {e2} = 1 ∧
    uniform_minimal_transversal_weight 2 {e1,e2} = 3/4 ∧
    uniform_minimal_transversal_weight 2 {e1,e2} + uniform_minimal_transversal_weight 2 (∅ : Finset (Finset (Fin 3))) <
      uniform_minimal_transversal_weight 2 {e1} + uniform_minimal_transversal_weight 2 {e2} ∧
    uniform_minimal_transversal_weight 2 {e1,e2} * uniform_minimal_transversal_weight 2 (∅ : Finset (Finset (Fin 3))) <
      uniform_minimal_transversal_weight 2 {e1} * uniform_minimal_transversal_weight 2 {e2} := by
  have h0 : private_weight 2 (∅ : Finset (Finset (Fin 3))) = 1 := by decide +kernel
  have h1 : private_weight 2 {e1} = 1 := by decide +kernel
  have h2 : private_weight 2 {e2} = 1 := by decide +kernel
  have h12 : private_weight 2 {e1,e2} = 3/4 := by decide +kernel
  have z0 : uniform_minimal_transversal_weight 2 (∅ : Finset (Finset (Fin 3))) = 1 := by
    rw [←private_weight_cast,h0]; norm_num
  have z1 : uniform_minimal_transversal_weight 2 {e1} = 1 := by
    rw [←private_weight_cast,h1]; norm_num
  have z2 : uniform_minimal_transversal_weight 2 {e2} = 1 := by
    rw [←private_weight_cast,h2]; norm_num
  have z12 : uniform_minimal_transversal_weight 2 {e1,e2} = 3/4 := by
    rw [←private_weight_cast,h12]; norm_num
  refine ⟨z0,z1,z2,z12,?_,?_⟩ <;> rw [z0,z1,z2,z12] <;> norm_num
end HarvestCounterexamples

open Finset HarvestCounterexamples in
open scoped Classical in
theorem uniform_transversal_supermodularity_counterexample :
    uniform_minimal_transversal_weight 2 (∅ : Finset (Finset (Fin 3))) = 1 ∧
    uniform_minimal_transversal_weight 2 {e1} = 1 ∧
    uniform_minimal_transversal_weight 2 {e2} = 1 ∧
    uniform_minimal_transversal_weight 2 {e1,e2} = 3/4 ∧
    uniform_minimal_transversal_weight 2 {e1,e2} + uniform_minimal_transversal_weight 2 (∅ : Finset (Finset (Fin 3))) <
      uniform_minimal_transversal_weight 2 {e1} + uniform_minimal_transversal_weight 2 {e2} ∧
    uniform_minimal_transversal_weight 2 {e1,e2} * uniform_minimal_transversal_weight 2 (∅ : Finset (Finset (Fin 3))) <
      uniform_minimal_transversal_weight 2 {e1} * uniform_minimal_transversal_weight 2 {e2} := by exact HarvestCounterexamples.supermodular_failure
