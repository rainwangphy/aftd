import AFTD.Prelude
import AFTD.Kb.Tcs.Op3412FixedPair

/-!
# op3412_fixed_order_obstruction

Topic: combinatorics   Node: 0ec4ca9652d5

Provenance: helper lemma. Experiment 81604 on one-sided reordering for OP-3412, an obstruction to keeping the red order fixed in the rank comparison.

Take the function count given by op3412_fixed_pair on three blue vertices 0,1,2 with red weights 9,6,22,1 and masks 1,5,0,2 in that order. The sum for relaxed=false along the three edges 1 to 0, 0 to 2 and 2 to 1 is 130. The sum for relaxed=true over the three ordered pairs in any permutation of the three blue vertices is at most 129, with equality for the order 0,2,1.
-/

theorem op3412_fixed_order_obstruction :
    let count : Bool → Fin 3 → Fin 3 → ℕ :=
      op3412_fixed_pair ![9, 6, 22, 1] ![1, 5, 0, 2]
    count false 1 0 + count false 0 2 + count false 2 1 = 130 ∧
    (∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
      count true x y + count true x z + count true y z ≤ 129) ∧
    count true 0 2 + count true 0 1 + count true 2 1 = 129 := by
  decide +kernel
