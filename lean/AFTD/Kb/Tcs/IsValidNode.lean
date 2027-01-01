import AFTD.Prelude
import AFTD.Kb.Tcs.ActiveTreeNode
import AFTD.Kb.Tcs.ActiveDepth
import AFTD.Kb.Tcs.ActiveDepths

/-!
# is_valid_node

Topic: graphs   Node: e13f9a171f04

Provenance: formalization of a published result. Source: arXiv:2612.47359 Section 2

The predicate is_valid_node on ActiveTreeNode D defined recursively by is_valid_node root = True and is_valid_node (child p K i) = (is_valid_node p ∧ active_depth p < 2 ^ D ∧ K ⊆ active_depths p ∧ K.card ≤ 3 * D ^ 4 - 1).
-/

/-- The validity predicate on ActiveTreeNode D: root is valid, and child p K _ is valid if p is valid, active_depth p < 2^D, K ⊆ active_depths p, and K.card ≤ 3 * D ^ 4 - 1. -/
def is_valid_node {D : ℕ} : ActiveTreeNode D → Prop
| .root => True
| .child p K _ => is_valid_node p ∧
    active_depth p < 2 ^ D ∧
    K ⊆ active_depths p ∧
    K.card ≤ 3 * D ^ 4 - 1
