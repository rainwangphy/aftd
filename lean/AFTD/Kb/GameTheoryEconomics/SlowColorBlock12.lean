import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SlowColorBlock12Mask

/-!
# slow_color_block12

Topic: combinatorial_games   Node: cc96c2f28617

Provenance: helper lemma. step towards sum_color_cost_degenerate_sharp

The tight 12-vertex block graph B on Fin 12, with vertex i adjacent to j iff bit j of slow_color_block12_mask i is set.
-/

/-- The 12-vertex tight block graph for the slow-coloring game. -/
def slow_color_block12 : SimpleGraph (Fin 12) := SimpleGraph.mk' ⟨fun i j => (slow_color_block12_mask i).testBit j, ⟨by decide, by decide⟩⟩
