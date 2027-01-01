import AFTD.Prelude
import AFTD.Kb.Tcs.PbtGlobalLuders
import AFTD.Kb.Tcs.PbtPortSignal

/-!
# pbt_triple_symmetric

Topic: quantum   Node: 53c6bee82880

Provenance: helper lemma. OP-4840, sanity check for the ordered spectator sum in pbt_global_luders.

Interchanging the two swaps from the excluded port to the spectators leaves the triple formula invariant.
-/

open scoped MatrixOrder ComplexOrder Matrix

theorem pbt_triple_symmetric {n d : ℕ} (P F G W : PbtOp n d) :
    pbt_triple P F G W = pbt_triple P G F W := by
  have h : G - F = -(F - G) := (neg_sub F G).symm
  simp only [pbt_triple, add_comm G F, h, neg_mul, mul_neg, neg_neg]
