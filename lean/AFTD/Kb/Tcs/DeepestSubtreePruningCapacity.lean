import AFTD.Prelude

/-!
# deepest_subtree_pruning_capacity

Topic: graphs   Node: 871f138a2737

Provenance: formalization of a published result. Source: arXiv:2612.24508 Lemma 4.1

For positive integers k and W, the deepest-subtree pruning capacity deepest_subtree_pruning_capacity k W is defined as the sum over i in the range of k of (i / W) + 1.
-/

/-- The deepest-subtree pruning capacity S_1(k, W) is the sum over i < k of ⌊i / W⌋ + 1. -/
def deepest_subtree_pruning_capacity (k W : ℕ) : ℕ := ∑ i ∈ Finset.range k, (i / W + 1)
