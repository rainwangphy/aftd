import AFTD.Prelude

/-!
# ActiveTreeNode

Topic: graphs   Node: d1b44820d546

Provenance: formalization of a published result. Source: arXiv:2612.47359 Section 2

The inductive type family ActiveTreeNode parameterized by D : ℕ with constructors root and child taking parent p : ActiveTreeNode D, a kept set K : Finset ℕ, and an index i : Fin (2 * (3 * D ^ 4) * (2 ^ D) ^ 2).
-/

/-- The inductive type family ActiveTreeNode (D : ℕ) of nodes in the active-set tree, with constructors root and child taking parent p, kept set K : Finset ℕ, and branching index i : Fin (2 * (3 * D ^ 4) * (2 ^ D) ^ 2). -/
inductive ActiveTreeNode (D : ℕ) : Type where
  | root : ActiveTreeNode D
  | child (p : ActiveTreeNode D) (K : Finset ℕ) (i : Fin (2 * (3 * D ^ 4) * (2 ^ D) ^ 2)) : ActiveTreeNode D
