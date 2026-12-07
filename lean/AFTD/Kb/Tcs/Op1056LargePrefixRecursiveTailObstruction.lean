import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056UnitLocatorPrefixObstruction
import AFTD.Kb.Tcs.Op1056CompressedInformationLinearTail
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.Op1056LargePrefixConditionalAssembly
import AFTD.Kb.Tcs.Op1056BoundedUnitLocatorModulus
import AFTD.Kb.Tcs.Op1056ProductLeTwoPowDeficits
import AFTD.Kb.Tcs.Op1056RecursiveTailTagCapacity
import AFTD.Kb.Tcs.Op1056RecursiveTailAffineCapacity
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op1056_large_prefix_recursive_tail_obstruction

Topic: combinatorics   Node: 1c942612b274

Provenance: helper lemma. OP-1056, https://arxiv.org/html/2611.03956 §5.2; combines the unit-locator and compressed-information routes.

Let a be a nondecreasing length-t sequence of alphabet sizes at least two. Let j be a zero-based index at least two where its recursive bound fails, and suppose every subsequent index satisfies its recursive bound. If the alphabet immediately before j has size at least 2 raised to the power 2 t!+1, then power t-j of the product of the complete graphs of orders a(i) is not well-covered.
-/

theorem op1056_large_prefix_recursive_tail_obstruction (t : ℕ) (a : Fin t → ℕ)
    (l j : Fin t) (hl : l.val+1 = j.val) (hj : 2 ≤ j.val)
    (ha : ∀ i, 2 ≤ a i) (mono : Monotone a)
    (fail : a j ≤ ∑ i∈Finset.Iio j, (a i-1))
    (tail : ∀ k, j < k → 1+∑ i∈Finset.Iio k, (a i-1) ≤ a k)
    (large : 2^(2*t.factorial+1) ≤ a l) :
    ¬simple_graph_is_well_covered
      (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val)) := by
  classical
  refine op1056_large_prefix_conditional_assembly t a l j hl hj ha mono fail tail large ?_ ?_ ?_ ?_ ?_
  · exact op1056_bounded_unit_locator_modulus t (a l) (ha l)
  · apply op1056_product_le_two_pow_deficits
    intro i hi
    have := ha i
    omega
  · intro m h
    exact op1056_recursive_tail_tag_capacity t a j tail m h
  · intro c q hc hf
    exact op1056_recursive_tail_affine_capacity t a j tail c q hc hf
  · intro m hm hu hin cap
    exact op1056_unit_locator_prefix_obstruction t a j m ha mono hj hm hu hin fail cap
