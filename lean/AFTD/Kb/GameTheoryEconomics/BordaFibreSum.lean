import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BordaTurnSet

/-!
# borda_fibre_sum

Topic: fair_division   Node: ab0678d10e54

Provenance: helper lemma. step towards op_2785_snake_unique_maximal_draft

The fibre sum of agent a: the sum over her turns t of the Borda weight m - t.
-/

/-- Agent `a`'s total Borda weight `Σ_{t ∈ X a} (m - t)`, the internal `F a` of `borda_arc_defect`. -/
def borda_fibre_sum {n m : ℕ} (W : Fin m → Fin n) (a : Fin n) : ℕ := ∑ t ∈ borda_turn_set W a, (m - t.val)
