import AFTD.Prelude

/-!
# rank_three_eight_leaf_cover_can_have_no_fourfold_row

Topic: graphs   Node: 6bf8852208b6

Provenance: helper lemma.

Eight leaves can satisfy the rank-three singleton-cut obstruction while every other row meets at most three leaves.
-/

open Finset
open scoped Classical

def op2092EightLeafBlocks : Fin 8 → Finset (Fin 4)
  | 0 => {0}
  | 1 => {1,2}
  | 2 => {1,3}
  | 3 => {2,3}
  | 4 => {2,3}
  | 5 => {1}
  | 6 => {0}
  | 7 => {0}

set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

theorem rank_three_eight_leaf_cover_can_have_no_fourfold_row :
  (∀ l : Fin 8, (op2092EightLeafBlocks l).card ≤ 2) ∧
  (∀ T : Finset (Fin 8), T.card = 6 →
    ∃ w : Fin 4, 3 ≤ (T.filter (fun l => w ∈ op2092EightLeafBlocks l)).card) ∧
  (∀ w : Fin 4,
    ((Finset.univ : Finset (Fin 8)).filter (fun l => w ∈ op2092EightLeafBlocks l)).card ≤ 3) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide
