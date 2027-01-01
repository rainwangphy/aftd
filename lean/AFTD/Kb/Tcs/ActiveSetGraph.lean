import AFTD.Prelude
import AFTD.Kb.Tcs.ActiveSetNode
import AFTD.Kb.Tcs.IsAncestor
import AFTD.Kb.Tcs.ActiveDepth
import AFTD.Kb.Tcs.ActiveDepths
import AFTD.Kb.Tcs.ActiveTreeNode
import AFTD.Kb.Tcs.LinearizedWengerGraph
import AFTD.Kb.Tcs.IsValidNode

/-!
# active_set_graph

Topic: graphs   Node: 51cffa0767fe

Provenance: formalization of a published result. Source: arXiv:2612.47359 Section 2

The bipartite SimpleGraph on ActiveSetNode D ⊕ ActiveSetNode D where Sum.inl q and Sum.inr p are adjacent if and only if is_ancestor q.1 p.1 and active_depth q.1 ∈ active_depths p.1, with no edges within the same side.
-/

/-- The bipartite simple graph on ActiveSetNode D ⊕ ActiveSetNode D with edges between left node q and right node p when is_ancestor q.1 p.1 and active_depth q.1 ∈ active_depths p.1. -/
def active_set_graph (D : ℕ) : SimpleGraph (ActiveSetNode D ⊕ ActiveSetNode D) where
  Adj u v := match u, v with
    | Sum.inl q, Sum.inr p => is_ancestor q.1 p.1 ∧ active_depth q.1 ∈ active_depths p.1
    | Sum.inr p, Sum.inl q => is_ancestor q.1 p.1 ∧ active_depth q.1 ∈ active_depths p.1
    | _, _ => False
  symm := ⟨by
    intro u v h
    cases u <;> cases v <;> (try contradiction) <;> exact h⟩
  loopless := ⟨by
    intro u h
    cases u <;> exact h⟩
