import AFTD.Prelude

/-!
# CapacitatedTree

Topic: algorithms   Node: dd636f08b24c

Provenance: formalization of a published result. Source: arXiv:2612.47002 Section 1.1

A capacitated tree with terminals V consists of a finite vertex type VT, an embedding of V into VT whose range is precisely the degree-one vertices (leaves) of a tree graph on VT, and symmetric nonnegative rational capacities supported on the tree edges.
-/

/-- A finite capacitated tree with terminal leaves identified with V and nonnegative rational capacities. -/
structure CapacitatedTree (V : Type*) [Fintype V] where
  VT : Type
  [fintypeVT : Fintype VT]
  [decEqVT : DecidableEq VT]
  leaf : V ↪ VT
  tree : SimpleGraph VT
  [decAdj : DecidableRel tree.Adj]
  is_tree : tree.IsTree
  is_leaf : ∀ u : VT, tree.degree u = 1 ↔ ∃ v : V, leaf v = u
  capacity : VT → VT → ℚ
  cap_nonneg : ∀ u v, 0 ≤ capacity u v
  cap_symm : ∀ u v, capacity u v = capacity v u
  cap_zero : ∀ u v, ¬ tree.Adj u v → capacity u v = 0
