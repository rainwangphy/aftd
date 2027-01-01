import AFTD.Prelude
import AFTD.Kb.Tcs.ActiveTreeNode
import AFTD.Kb.Tcs.ActiveDepth

/-!
# active_depths

Topic: graphs   Node: ec190b76dfc3

Provenance: formalization of a published result. Source: arXiv:2612.47359 Section 2

The function active_depths from ActiveTreeNode D to Finset ℕ defined recursively by active_depths root = ∅ and active_depths (child p K i) = insert (active_depth p + 1) K.
-/

/-- The function active_depths : ActiveTreeNode D → Finset ℕ mapping root to ∅ and child p K _ to insert (active_depth p + 1) K. -/
def active_depths {D : ℕ} : ActiveTreeNode D → Finset ℕ
| .root => ∅
| .child p K _ => insert (active_depth p + 1) K
