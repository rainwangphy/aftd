import AFTD.Prelude
import AFTD.Kb.Tcs.ActiveTreeNode

/-!
# is_ancestor

Topic: graphs   Node: aec9c5bd11a8

Provenance: formalization of a published result. Source: arXiv:2612.47359 Section 2

The reflexive ancestor relation is_ancestor q on ActiveTreeNode D defined recursively by is_ancestor q root = (q = root) and is_ancestor q (child p K i) = (q = child p K i ∨ is_ancestor q p).
-/

/-- Reflexive ancestor predicate on ActiveTreeNode D: is_ancestor q root is (q = root), and is_ancestor q (child p _ _) is (q = child p _ _ ∨ is_ancestor q p). -/
def is_ancestor {D : ℕ} (q : ActiveTreeNode D) : ActiveTreeNode D → Prop
| .root => q = .root
| c@(.child p _ _) => q = c ∨ is_ancestor q p
