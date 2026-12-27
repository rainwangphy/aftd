import AFTD.Prelude

/-!
# slow_color_block12_mask

Topic: combinatorial_games   Node: b7211237827b

Provenance: helper lemma. step towards sum_color_cost_degenerate_sharp

Row adjacency bitmasks of the tight 12-vertex block B: vertex i is adjacent to j if and only if bit j of entry i is set. The table is symmetric with no loops and has 21 edges.
-/

/-- Adjacency bitmasks of the 12-vertex tight block used in the counterexample to `sum_color_cost_degenerate_sharp`. -/
def slow_color_block12_mask : Fin 12 → ℕ := ![1312, 3648, 1408, 640, 1152, 257, 3586, 1052, 1573, 330, 471, 66]
