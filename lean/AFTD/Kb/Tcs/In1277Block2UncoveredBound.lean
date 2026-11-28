import AFTD.Prelude
import AFTD.Kb.Tcs.In1277Block2LoneLeaves

/-!
# in1277_block2_uncovered_bound

Topic: graphs   Node: 679a676ae11c

Provenance: helper lemma. step towards in1277_seven_control_right_reserved_internal_matching

The number of vertices of Sc left uncovered by the canonical block-2 matching: if 14 is in Sc and there is a lone leaf, 14 absorbs one lone leaf, so the count is (lone leaves - 1); if 14 is in Sc and there is no lone leaf, 14 is matched internally and exactly one vertex is uncovered; if 14 is absent, every lone leaf stays uncovered.
-/

/-- Uncovered-vertex count of the canonical block-2 matching of Sc. -/
def in1277_block2_uncovered_bound (Sc : Finset (Fin 28)) : ℕ := if (14 : Fin 28) ∈ Sc then (if (in1277_block2_lone_leaves Sc).card = 0 then 1 else (in1277_block2_lone_leaves Sc).card - 1) else (in1277_block2_lone_leaves Sc).card
