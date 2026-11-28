import AFTD.Prelude

/-!
# in1277_leaf_partner

Topic: graphs   Node: d26daa1b3b03

Provenance: helper lemma. step towards in1277_seven_control_right_reserved_internal_matching

The partner involution on the six non-hub vertices 15,...,20 of block 2: 15<->16, 17<->18, 19<->20, and every other vertex (in particular 14 and 21..27) is fixed.
-/

/-- Fixed-point-free-on-{15,...,20} involution giving the three internal edges of block 2 of in1261_seven_graph. -/
def in1277_leaf_partner (x : Fin 28) : Fin 28 := if x = 15 then 16 else if x = 16 then 15 else if x = 17 then 18 else if x = 18 then 17 else if x = 19 then 20 else if x = 20 then 19 else x
