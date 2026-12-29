import AFTD.Prelude
import AFTD.Kb.Tcs.ResTree
import AFTD.Kb.Tcs.ResLineSize
import AFTD.Kb.Tcs.CnfLit

/-!
# res_tree_lp_to_cp

Topic: proof_complexity   Node: 0566708bef7f

Provenance: helper lemma. Reverse direction of the simulation under study in OP-4386. Res(CP) extends Res(LP) by arXiv:2612.38111 §2.3.

For every CNF F and every finite set D of rational inequalities, a derivation res_tree false n F D s gives res_tree true n F D s at the very same size.
-/

theorem res_tree_lp_to_cp {n : ℕ} {F : List (List (CnfLit (Fin n)))}
    {D : Finset ((Fin n → ℚ) × ℚ)} {s : ℕ} (h : res_tree false n F D s) :
    res_tree true n F D s := by
  induction h with
  | input C h => exact res_tree.input C h
  | lower i => exact res_tree.lower i
  | upper i => exact res_tree.upper i
  | boolean i => exact res_tree.boolean i
  | integer h => cases h
  | weaken Γ f s d ih => exact res_tree.weaken Γ f s ih
  | remove Γ b hb s d ih => exact res_tree.remove Γ b hb s ih
  | combine Γ k hk f w hw s d ih => exact res_tree.combine Γ k hk f w hw s ih
  | round h => cases h
