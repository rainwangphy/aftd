import AFTD.Prelude
import AFTD.Kb.Tcs.Grid57PairCost

/-!
# grid57_pair_cost_matches_rectangles

Topic: combinatorics   Node: d201fabaa185

Provenance: helper lemma. OP-1867: sorted-column finite obstruction computed in experiments 43999 and 44004–44005; related work arXiv:2611.19635 section 6.

The stored pair-cost table gives exactly the number of monochromatic rectangles formed by the two displayed five-bit columns.
-/

theorem grid57_pair_cost_matches_rectangles (a b : Fin 32) : grid57_pair_cost a b =
  ((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 < p.2 ∧
    a.val.testBit p.1.val = a.val.testBit p.2.val ∧
    a.val.testBit p.1.val = b.val.testBit p.1.val ∧
    a.val.testBit p.1.val = b.val.testBit p.2.val)).card := by
  revert a b
  decide
