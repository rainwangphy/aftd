import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056BinaryFivePowerThreeWellCovered
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op1056_earlier_failure_power_obstruction_false

Topic: combinatorics   Node: fc74358cabab

Provenance: helper lemma. OP-1056, https://arxiv.org/html/2611.03956 §5.2; a counterexample to the unrestricted earlier-failure strengthening.

There is an ordered complete-graph product with an index j≥2 at which the recursive inequality fails, yet its power at t-j is well-covered.
-/

theorem op1056_earlier_failure_power_obstruction_false :
    ∃ (t : ℕ) (a : Fin t → ℕ) (j : Fin t),
      (∀ i, 2 ≤ a i) ∧ Monotone a ∧ 2 ≤ j.val ∧
      a j ≤ ∑ i∈Finset.Iio j, (a i-1) ∧
      simple_graph_is_well_covered
        (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val)) := by
  refine ⟨5, (fun _ : Fin 5 => 2), ⟨2,by decide⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; norm_num
  · exact monotone_const
  · decide
  · norm_num [show Finset.Iio (⟨2,by decide⟩ : Fin 5) = {0,1} by decide]
  · exact op1056_binary_five_power_three_well_covered
