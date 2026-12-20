import AFTD.Prelude
import AFTD.Kb.Tcs.SchurTriangleAtom

/-!
# schur_chain_atom

Topic: quantum   Node: 69c308590928

Provenance: helper lemma. step towards schur_full_order_linear_deficit

schur_chain_atom k w is the global atom of the glued chain of k triangle blocks indexed by the word w : Fin k → Fin 6: coordinate 0 is 1, and for j < k the five coordinates of block j are the accumulated phase (product over m < j of coordinate 1 of block m's atom) times coordinates 1..5 of block j's atom, so the blocks are glued by identifying coordinate 1 (the glue-out) of block j with coordinate 0 (the anchor) of block j+1; the order is 5k+1.
-/

open scoped BigOperators in
/-- Global atoms of the glued chain of k triangle blocks, indexed by words w : Fin k → Fin 6, on coordinates Fin (5k+1). -/
noncomputable def schur_chain_atom (k : ℕ) (w : Fin k → Fin 6) (q : Fin (5 * k + 1)) : ℂ := if hq : q.val = 0 then 1
  else
    let j : Fin k := ⟨(q.val - 1) / 5, by
      have hq' : q.val < 5 * k + 1 := q.isLt
      have h0 : 0 < q.val := Nat.pos_of_ne_zero hq
      omega⟩
    let i : Fin 5 := ⟨(q.val - 1) % 5, by omega⟩
    (∏ m : Fin k, if m.val < j.val then schur_triangle_atom (w m) 1 else 1) *
      schur_triangle_atom (w j) ⟨i.val + 1, by omega⟩
