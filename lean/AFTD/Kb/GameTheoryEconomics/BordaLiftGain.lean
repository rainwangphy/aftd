import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BordaArcPrefix
import AFTD.Kb.GameTheoryEconomics.BordaTurnSet
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# borda_lift_gain

Topic: fair_division   Node: 95d9f55ff7ab

Provenance: helper lemma. step towards op_2785_snake_unique_maximal_draft

For a turn g not belonging to i or j, the gain the arc transfer extracts from g: the best future rise of the prefix sum H.
-/

/-- The lift gain of turn `g`: the maximum over later turns `y ≥ g` of the prefix-sum increment `H y - H g` (a natural number). -/
def borda_lift_gain {n m : ℕ} (W : Fin m → Fin n) (i j : Fin n)
    (hj : (borda_turn_set W j).Nonempty) (g : Fin m) : ℕ := ((Finset.univ.filter (fun y : Fin m => g ≤ y)).image
      (fun y => borda_arc_prefix W i j hj y - borda_arc_prefix W i j hj g)).max'
    (Finset.Nonempty.image ⟨g, by simp⟩ _) |>.toNat
