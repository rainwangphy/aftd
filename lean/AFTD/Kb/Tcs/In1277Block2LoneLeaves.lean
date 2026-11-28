import AFTD.Prelude
import AFTD.Kb.Tcs.In1277LeafPartner

/-!
# in1277_block2_lone_leaves

Topic: graphs   Node: 8994706ec8e7

Provenance: helper lemma. step towards in1277_seven_control_right_reserved_internal_matching

The vertices of Sc among 15,...,20 whose partner under the block-2 involution is not in Sc: the leaves that cannot be matched inside Sc.
-/

/-- Leaves of block 2 present in Sc whose block-2 partner is absent. -/
def in1277_block2_lone_leaves (Sc : Finset (Fin 28)) : Finset (Fin 28) := Sc.filter (fun x => x ∈ ({15,16,17,18,19,20} : Finset (Fin 28)) ∧ in1277_leaf_partner x ∉ Sc)
