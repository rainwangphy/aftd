import AFTD.Prelude
import AFTD.Kb.Tcs.TruncPolyTensorRankLe

/-!
# op_4338_partial_n2_le_3

Topic: algebraic_complexity   Node: 8076ca424a90

Provenance: formalization of a published result. Source: arXiv:2612.34217 Section II

Over the field ZMod 2, the bilinear complexity of truncated polynomial multiplication modulo x^2 is at most 3.
-/

/-- Truncated polynomial multiplication modulo x^2 over ZMod 2 has bilinear complexity at most 3. -/
theorem op_4338_partial_n2_le_3 : trunc_poly_tensor_rank_le (ZMod 2) 2 3 := by
  use ![![1, 0], ![0, 1], ![1, 1]], ![![1, 0], ![0, 1], ![1, 1]], ![![1, 1], ![0, 1], ![0, 1]]
  decide
