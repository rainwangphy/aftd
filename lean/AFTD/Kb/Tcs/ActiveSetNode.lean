import AFTD.Prelude
import AFTD.Kb.Tcs.ActiveTreeNode
import AFTD.Kb.Tcs.IsValidNode

/-!
# ActiveSetNode

Topic: graphs   Node: b0bf6bb1748e

Provenance: formalization of a published result. Source: arXiv:2612.47359 Section 2

ActiveSetNode D is the subtype of nodes p : ActiveTreeNode D satisfying is_valid_node p and p ≠ ActiveTreeNode.root.
-/

/-- The subtype of non-root valid nodes p : ActiveTreeNode D with is_valid_node p and p ≠ .root. -/
def ActiveSetNode (D : ℕ) : Type := {p : ActiveTreeNode D // is_valid_node p ∧ p ≠ .root}
