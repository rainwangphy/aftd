import AFTD.Prelude
import AFTD.Kb.Tcs.TruncPolyTensorRankLe

/-!
# op_4338_partial_n3_le_5

Topic: algebraic_complexity   Node: c49d47192b05

Provenance: formalization of a published result. Source: arXiv:2612.34217 Section II

Over the field ZMod 2, the bilinear complexity of truncated polynomial multiplication modulo x^3 is at most 5.
-/

/-- Truncated polynomial multiplication modulo x^3 over ZMod 2 has bilinear complexity at most 5. -/
theorem op_4338_partial_n3_le_5 : trunc_poly_tensor_rank_le (ZMod 2) 3 5 := by
  use ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 1], ![1, 0, 1]],
      ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 1], ![1, 0, 1]],
      ![![1, 1, 1], ![0, 1, 1], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1]]
  decide
