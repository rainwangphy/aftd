import AFTD.Prelude

/-!
# digraph_has_terminal_pivot

Topic: graphs   Node: 4a9e0c254800

Provenance: formalization of a published result. Source: arXiv:2612.31750, Sec. 5

A digraph D has a terminal pivot for S if there exists a vertex r and two arc-disjoint subdigraphs H⁻ and H⁺ of D such that in H⁻ every terminal in S has a directed path to r, and in H⁺ there is a directed path from r to every terminal in S.
-/

/-- D has a pivot vertex r and arc-disjoint subdigraphs connecting S to r and r to S. -/
def digraph_has_terminal_pivot {V : Type*} (D : Digraph V) (S : Set V) : Prop := ∃ (r : V) (H_in H_out : Digraph V),
    (∀ u v, H_in.Adj u v → D.Adj u v) ∧
    (∀ u v, H_out.Adj u v → D.Adj u v) ∧
    (∀ u v, ¬ (H_in.Adj u v ∧ H_out.Adj u v)) ∧
    (∀ s ∈ S, Relation.ReflTransGen H_in.Adj s r) ∧
    (∀ s ∈ S, Relation.ReflTransGen H_out.Adj r s)
