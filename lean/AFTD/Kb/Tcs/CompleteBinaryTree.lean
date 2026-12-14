import AFTD.Prelude
import AFTD.Kb.Tcs.CompleteBinaryTreeNode

/-!
# completeBinaryTree

Topic: combinatorics   Node: 96012c4ac8ea

Provenance: formalization of a published result. Source: arXiv:2612.08173 Section 2

The complete binary tree of height h as a simple graph on CompleteBinaryTreeNode h, with edges between parent prefixes and their one-step extensions.
-/

/-- The complete binary tree of height h as a simple graph. -/
def completeBinaryTree (h : ℕ) : SimpleGraph (CompleteBinaryTreeNode h) := SimpleGraph.fromEdgeSet {e | ∃ (k : ℕ) (hk : k + 1 < h + 1) (f : Fin (k + 1) → Bool),
    let u : CompleteBinaryTreeNode h := ⟨⟨k, by omega⟩, fun i => f i.castSucc⟩
    let v : CompleteBinaryTreeNode h := ⟨⟨k + 1, hk⟩, f⟩
    e = s(u, v)}
