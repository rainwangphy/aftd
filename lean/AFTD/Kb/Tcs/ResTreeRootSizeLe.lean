import AFTD.Prelude
import AFTD.Kb.Tcs.ResTree
import AFTD.Kb.Tcs.ResLineSizePos
import AFTD.Kb.Tcs.ResLineSize
import AFTD.Kb.Tcs.CnfLit
import AFTD.Kb.Tcs.CnfClauseToLin
import AFTD.Kb.Tcs.CnfLitDecidableEq
import AFTD.Kb.Tcs.LinIneq

/-!
# res_tree_root_size_le

Topic: proof_complexity   Node: c3e7281f16c9

Provenance: helper lemma. Sanity check for the binary tree encoding of OP-4386, arXiv:2612.38111 §§2.1 and 2.3.

In either mode of res_tree, the cost of the root line is at most the size of the derivation.
-/

theorem res_tree_root_size_le {cp : Bool} {n : ℕ} {F : List (List (CnfLit (Fin n)))}
    {D : Finset ((Fin n → ℚ) × ℚ)} {s : ℕ} (h : res_tree cp n F D s) :
    res_line_size D ≤ s := by
  cases h <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _
