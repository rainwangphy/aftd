import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BordaArcEps
import AFTD.Kb.GameTheoryEconomics.BordaTurnSet

/-!
# borda_arc_prefix

Topic: fair_division   Node: b4c326837281

Provenance: helper lemma. step towards op_2785_snake_unique_maximal_draft

The running sum of the sign function up to turn y.
-/

/-- Prefix sums of the arc sign function: `H y = Σ_{t ≤ y} ε t`. -/
def borda_arc_prefix {n m : ℕ} (W : Fin m → Fin n) (i j : Fin n)
    (hj : (borda_turn_set W j).Nonempty) (y : Fin m) : ℤ := ∑ t ∈ Finset.univ.filter (fun t : Fin m => t ≤ y), borda_arc_eps W i j hj t
