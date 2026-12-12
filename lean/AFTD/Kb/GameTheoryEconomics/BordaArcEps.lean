import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BordaTurnSet

/-!
# borda_arc_eps

Topic: fair_division   Node: b70be1de4659

Provenance: helper lemma. step towards op_2785_snake_unique_maximal_draft

The step function whose prefix sums drive the arc defect: -1 on i's turns, +1 on j's turns except the last, 0 elsewhere.
-/

/-- The sign function of the Borda arc transfer: `-1` at turns of `i`, `+1` at turns of `j` other than `j`'s last turn, `0` elsewhere. -/
def borda_arc_eps {n m : ℕ} (W : Fin m → Fin n) (i j : Fin n)
    (hj : (borda_turn_set W j).Nonempty) (t : Fin m) : ℤ := if W t = i then -1 else if W t = j ∧ t ≠ (borda_turn_set W j).max' hj then 1 else 0
