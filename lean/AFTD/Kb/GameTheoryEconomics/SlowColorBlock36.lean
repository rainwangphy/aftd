import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SlowColorBlock12Mask

/-!
# slow_color_block36

Topic: combinatorial_games   Node: a75df3db7422

Provenance: helper lemma. step towards sum_color_cost_degenerate_sharp

The glued 36-vertex graph: three copies of the tight 12-vertex block B (first coordinate), with the three copies of vertex 11 joined into a triangle (vertices with second coordinate 11 and distinct first coordinates).
-/

/-- Three copies of the 12-vertex tight block glued by a triangle on the three copies of vertex 11. -/
def slow_color_block36 : SimpleGraph (Fin 3 × Fin 12) := SimpleGraph.mk' ⟨fun x y => if x.1 = y.1 then (slow_color_block12_mask x.2).testBit y.2
    else (x.2 == 11) && (y.2 == 11), ⟨by decide, by decide⟩⟩
