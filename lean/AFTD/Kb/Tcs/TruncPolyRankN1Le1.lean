import AFTD.Prelude
import AFTD.Kb.Tcs.TruncPolyTensorRankLe

/-!
# trunc_poly_rank_n1_le_1

Topic: algebraic_complexity   Node: 2b8dd5653987

Provenance: helper lemma. folklore

The bilinear complexity of truncated polynomial multiplication modulo x^1 over ZMod 2 is at most 1.
-/

/-- Truncated polynomial multiplication modulo x^1 over ZMod 2 requires at most 1 multiplication. -/
theorem trunc_poly_rank_n1_le_1 : trunc_poly_tensor_rank_le (ZMod 2) 1 1 := by
  unfold trunc_poly_tensor_rank_le
  refine ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, ?_⟩
  intro i j k
  fin_cases i; fin_cases j; fin_cases k
  decide
