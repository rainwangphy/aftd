import AFTD.Prelude

/-!
# is_subtree_descendant

Topic: graphs   Node: 4b17a75f8c19

Provenance: formalization of a published result. Source: arXiv:2612.24884

In the induced tree on S rooted at r, a vertex y is a descendant of x if the unique simple path in S from r to y passes through x.
-/

/-- A vertex y is a descendant of x in the induced tree on S rooted at r if the simple path from r to y in S contains x. -/
def is_subtree_descendant {V : Type*} (H : SimpleGraph V) (S : Set V) (r x y : V) : Prop := y ∈ S ∧ ∃ p : H.Walk r y, p.IsPath ∧ (∀ z ∈ p.support, z ∈ S) ∧ x ∈ p.support
