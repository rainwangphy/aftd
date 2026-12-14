import AFTD.Prelude
import AFTD.Kb.Tcs.LuMarkedTerminalRecurrenceObstruction

/-!
# lu_prime_cubic_determinant_obstruction

Topic: graphs   Node: 9eeebde341d4

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Experiments 61596 and 61597. The prime-denominator approach must allow the determinant to vary. Fixed K=1 gives no full survivors in this recurrence.

In the cubic coefficient recurrence LUCubic over residues modulo five restrict D=t³+a t²+b t+c to cubics with no root and Y=i+j t+k t²+l t³ to constants i=2 or 3 and nonzero leading coefficient l. Exactly twelve pairs pass four steps and none pass five.
-/

open LUCubic in
theorem lu_prime_cubic_determinant_obstruction :
    let cnt := fun r : ℕ => add4 fun l =>
      add5 fun a => add5 fun b => add5 fun c =>
        if (add5 fun u => if (c+u*(b+u*(a+u)))%5 == 0 then 1 else 0) == 0 then
          add5 fun j => add5 fun k =>
            (if run r a b c 2 j k l then 1 else 0) +
            (if run r a b c 3 j k l then 1 else 0)
        else 0
    cnt 4 = 12 ∧ cnt 5 = 0 := by
  decide
