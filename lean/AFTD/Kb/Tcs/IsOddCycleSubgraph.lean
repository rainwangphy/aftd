import AFTD.Prelude

/-!
# is_odd_cycle_subgraph

Topic: graphs   Node: 704643b5e28a

Provenance: original. Related work: arXiv:2612.27709 Section 5.1

A subgraph S of a simple graph H is an odd cycle subgraph if S is the subgraph formed by a cycle walk of odd length in H.
-/

/-- Predicate that a subgraph of H is an odd cycle. -/
def is_odd_cycle_subgraph {V : Type*} (H : SimpleGraph V) (S : H.Subgraph) : Prop := ∃ (u : V) (p : H.Walk u u), p.IsCycle ∧ Odd p.length ∧ S = p.toSubgraph
