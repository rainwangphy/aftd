import AFTD.Prelude

/-!
# split_side_block_reversal_order

Topic: combinatorics   Node: 5758e5e4c183

Provenance: helper lemma. step towards one_anchor_free_split_system_exact_maximum

The cyclic order A ++ reverse(B) of Fin n where A = {0, …, n/2 - 1} is the first half of the labels and B = {n/2, …, n-1} the second half: explicitly 0, 1, …, n/2-1, n-1, n-2, …, n/2.
-/

/-- The cyclic order taking the first half of the labels forwards and the second half backwards. -/
def split_side_block_reversal_order (n : ℕ) : List (Fin n) := (List.finRange n).filter (fun i => i.1 < n / 2) ++ ((List.finRange n).filter (fun i => n / 2 ≤ i.1)).reverse
