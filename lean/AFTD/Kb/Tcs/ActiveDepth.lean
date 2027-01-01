import AFTD.Prelude
import AFTD.Kb.Tcs.ActiveTreeNode

/-!
# active_depth

Topic: graphs   Node: c9f61eb54982

Provenance: formalization of a published result. Source: arXiv:2612.47359 Section 2

The function active_depth from ActiveTreeNode D to ℕ defined recursively by active_depth root = 0 and active_depth (child p K i) = active_depth p + 1.
-/

/-- The function active_depth : ActiveTreeNode D → ℕ mapping root to 0 and child p _ _ to active_depth p + 1. -/
def active_depth {D : ℕ} : ActiveTreeNode D → ℕ
| .root => 0
| .child p _ _ => active_depth p + 1
