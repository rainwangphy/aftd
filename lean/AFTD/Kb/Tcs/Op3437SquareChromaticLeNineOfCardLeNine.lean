import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphPower

/-!
# op_3437_square_chromatic_le_nine_of_card_le_nine

Topic: graphs   Node: 8916c8e8f5e3

Provenance: helper lemma. folklore

For every finite simple graph G on at most 9 vertices, the square graph G^2 has chromatic number at most 9.
-/

/-- The square of any finite graph on at most 9 vertices has chromatic number at most 9. -/
theorem op_3437_square_chromatic_le_nine_of_card_le_nine {V : Type*} [Fintype V] (G : SimpleGraph V) (hcard : Fintype.card V ≤ 9) : (simple_graph_power G 2).chromaticNumber ≤ 9 :=
  SimpleGraph.chromaticNumber_le_card.trans (Nat.cast_le.mpr hcard)
