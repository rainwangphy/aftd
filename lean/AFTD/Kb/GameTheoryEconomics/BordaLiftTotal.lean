import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BordaLiftGain
import AFTD.Kb.GameTheoryEconomics.BordaTurnSet

/-!
# borda_lift_total

Topic: fair_division   Node: 19fe3af2ded6

Provenance: helper lemma. step towards op_2785_snake_unique_maximal_draft

The total amount the arc transfer gains from turns of third agents.
-/

/-- The total lift gain: the sum of the lift gains of all turns belonging to neither `i` nor `j`. -/
def borda_lift_total {n m : ℕ} (W : Fin m → Fin n) (i j : Fin n)
    (hj : (borda_turn_set W j).Nonempty) : ℕ := ∑ g ∈ Finset.univ.filter (fun g => W g ≠ i ∧ W g ≠ j), borda_lift_gain W i j hj g
