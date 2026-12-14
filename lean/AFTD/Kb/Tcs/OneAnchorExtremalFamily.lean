import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSideCircularIntervalSides
import AFTD.Kb.Tcs.SplitSideBlockReversalOrder

/-!
# one_anchor_extremal_family

Topic: combinatorics   Node: 8f01b56fe973

Provenance: helper lemma. step towards one_anchor_free_split_system_exact_maximum

The union of the circular split systems of the natural cyclic order 0,1,…,n-1 and of the block-reversal order 0,1,…,n/2-1,n-1,…,n/2, every side normalised to omit the label 0. This is the candidate family attaining the claimed maximum.
-/

/-- The candidate extremal family: the union of the circular split systems of the orders 0,1,…,n-1 and 0,1,…,n/2-1,n-1,…,n/2, all sides normalised to omit 0. -/
def one_anchor_extremal_family (n : ℕ) (hn : 1 ≤ n) : Finset (Finset (Fin n)) := split_side_circular_interval_sides (⟨0, by omega⟩ : Fin n) (List.finRange n) ∪ split_side_circular_interval_sides (⟨0, by omega⟩ : Fin n) (split_side_block_reversal_order n)
