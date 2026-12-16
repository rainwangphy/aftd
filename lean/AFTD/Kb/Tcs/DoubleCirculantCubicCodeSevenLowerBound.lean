import AFTD.Prelude
import AFTD.Kb.Tcs.CirculantCubicMatrix

/-!
# double_circulant_cubic_code_seven_lower_bound

Topic: information   Node: c6b9058a2d4b

Provenance: helper lemma. arXiv:2612.19877, Example 2(1)

For p = 7, every non-zero message α : ZMod 7 → ZMod 2 produces a codeword in the double circulant cubic residue code of Hamming weight at least 3.
-/

/-- Every non-zero codeword in the double circulant cubic residue code for p = 7 has Hamming weight at least 3. -/
theorem double_circulant_cubic_code_seven_lower_bound (α : ZMod 7 → ZMod 2) (hα : α ≠ 0) : 3 ≤ hammingNorm (Sum.elim α (Matrix.vecMul α (circulant_cubic_matrix 7))) := by
  revert α hα
  decide
