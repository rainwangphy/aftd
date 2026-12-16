import AFTD.Prelude
import AFTD.Kb.Tcs.CirculantCubicMatrix

/-!
# double_circulant_cubic_code_seven_weight_three_witness

Topic: information   Node: fe5803efe9dd

Provenance: helper lemma. arXiv:2612.19877, Example 2(1)

For p = 7, the standard basis message α = (1, 0, 0, 0, 0, 0, 0) produces a codeword in the double circulant cubic residue code of Hamming weight exactly 3.
-/

/-- A witness codeword of Hamming weight exactly 3 for p = 7. -/
theorem double_circulant_cubic_code_seven_weight_three_witness : hammingNorm (Sum.elim (fun (x : ZMod 7) => if x = 0 then (1 : ZMod 2) else 0) (Matrix.vecMul (fun (x : ZMod 7) => if x = 0 then (1 : ZMod 2) else 0) (circulant_cubic_matrix 7))) = 3 := rfl
