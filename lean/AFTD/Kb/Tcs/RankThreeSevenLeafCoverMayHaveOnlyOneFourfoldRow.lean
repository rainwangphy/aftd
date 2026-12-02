import AFTD.Prelude

/-!
# rank_three_seven_leaf_cover_may_have_only_one_fourfold_row

Topic: graphs   Node: 45df3a6054a3

Provenance: helper lemma.

Seven leaves can satisfy the rank-three singleton-cut obstruction with only one row meeting four leaves.
-/

open Finset
open scoped Classical

def op2092SevenLeafBlocks (l : Fin 7) : Finset (Fin 2) := if l.val < 3 then {0} else {1}

set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

theorem rank_three_seven_leaf_cover_may_have_only_one_fourfold_row :
  (∀ l : Fin 7, (op2092SevenLeafBlocks l).card ≤ 2) ∧
  (∀ w : Fin 2, ((Finset.univ : Finset (Fin 7)).filter (fun l => w ∈ op2092SevenLeafBlocks l)).card ≤ 4) ∧
  (∀ T : Finset (Fin 7), T.card = 5 →
    ∃ w : Fin 2, 3 ≤ (T.filter (fun l => w ∈ op2092SevenLeafBlocks l)).card) ∧
  ¬ ∃ w z : Fin 2, w ≠ z ∧
    4 ≤ ((Finset.univ : Finset (Fin 7)).filter (fun l => w ∈ op2092SevenLeafBlocks l)).card ∧
    4 ≤ ((Finset.univ : Finset (Fin 7)).filter (fun l => z ∈ op2092SevenLeafBlocks l)).card := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
