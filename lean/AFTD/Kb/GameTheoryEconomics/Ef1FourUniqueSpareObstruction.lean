import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourLinkIncompatible
import AFTD.Kb.GameTheoryEconomics.Ef1FourInvariantCorrection

/-!
# ef1_four_unique_spare_obstruction

Topic: fair_division   Node: c3c842bdd764

Provenance: helper lemma. Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Fixed-base obstruction on the route via ef1_four_vacancy_second_round. No base items may move or be erased.

There is a rank table on four fixed bases with three moving items such that the path cube has odd ordinary favorite parity. Exactly one of the 64 placements gives at least three acceptable slots for a common observer, allowing one mover deletion in total per comparison. That placement sends movers to 0,0,3 and the acceptable slots are exactly 0,2,3. On this placement a fourth observer valuing a bundle at one if it contains either of the first two movers and zero otherwise fails the EF1 comparison from slot 1 to slot 0.
-/

namespace EfOnly
open EfLink

/-- For the three observers at least three slots must pass. The only
allowed such case here has bits 0, 2 and 3 set. -/
def sole (r : ℕ) : Bool :=
  slots.all fun a => slots.all fun b => slots.all fun c =>
    let s := support r (a,b,c,4)
    if a == 0 && b == 0 && c == 3 then s == 13 else size s < 3

def code : ℕ :=
  24648249799153667382599818809041969122299395787581736025630885290998252431310320574862295561796374672

/-- Fourth observer wants either of the first two movers. -/
def binary : ℕ := ((List.range 64).map fun i => if i % 4 = 0 then 0 else 1 <<< (6*i)).sum

end EfOnly

set_option maxHeartbeats 3500000 in
open EfOnly EfLink in
theorem ef1_four_unique_spare_obstruction :
    ∃ r : ℕ, EfCorrection.count r % 2 = 1 ∧ sole r = true ∧
      acceptable binary (pack (0,0,3,4) 1) (pack (0,0,3,4) 0) = false := by
  refine ⟨code, ?_, ?_, ?_⟩ <;> decide +kernel
