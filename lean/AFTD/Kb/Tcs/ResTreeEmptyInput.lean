import AFTD.Prelude
import AFTD.Kb.Tcs.ResTree
import AFTD.Kb.Tcs.CnfClauseToLin
import AFTD.Kb.Tcs.ResLineSize
import AFTD.Kb.Tcs.CnfLit
import AFTD.Kb.Tcs.CnfLitDecidableEq
import AFTD.Kb.Tcs.LinIneq

/-!
# res_tree_empty_input

Topic: proof_complexity   Node: 548e20e9a6aa

Provenance: helper lemma. Sanity check for the binary tree encoding of OP-4386, arXiv:2612.38111 §§2.1 and 2.3.

In either mode, if the CNF list F on n variables contains the empty clause, the singleton contradiction {(0,1)} has a derivation of size exactly res_line_size {(0,1)}.
-/

theorem res_tree_empty_input (cp : Bool) {n : ℕ} {F : List (List (CnfLit (Fin n)))}
    (h : [] ∈ F) :
    res_tree cp n F {(0,1)} (res_line_size (n := n) {(0,1)}) := by
  simpa [cnf_clause_to_lin, Pi.zero_def] using res_tree.input (cp := cp) (F := F) [] h
