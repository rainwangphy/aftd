import AFTD.Prelude

/-!
# CompleteBinaryTreeNode

Topic: combinatorics   Node: 864b31bfb9b6

Provenance: formalization of a published result. Source: arXiv:2612.08173 Section 2

The vertices of a complete binary tree of height h, indexed by their depth k ≤ h and path of choices from the root.
-/

/-- The vertex type of the complete binary tree of height h. -/
def CompleteBinaryTreeNode (h : ℕ) : Type := Σ (k : Fin (h + 1)), (Fin k.1 → Bool)
