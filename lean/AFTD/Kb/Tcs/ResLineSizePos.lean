import AFTD.Prelude
import AFTD.Kb.Tcs.ResLineSize

/-!
# res_line_size_pos

Topic: proof_complexity   Node: c88339b185ec

Provenance: helper lemma. Sanity check for the binary tree encoding of OP-4386, arXiv:2612.38111 §§2.1 and 2.3.

Every finite line over n variables has strictly positive binary node cost, including the empty disjunction.
-/

theorem res_line_size_pos {n : ℕ} (D : Finset ((Fin n → ℚ) × ℚ)) :
    0 < res_line_size D := by
  unfold res_line_size
  omega
