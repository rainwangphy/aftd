import AFTD.Prelude

/-!
# is_universal_proof_graph

Topic: automata   Node: 982498cd4303

Provenance: formalization of a published result. Source: arXiv:2611.37976, Section 1

A proof graph relation rho is universal with respect to an invariant relation inv_rel if the equivalence closure of rho coincides with inv_rel on all pairs of nodes.
-/

/-- A proof graph is universal if its equivalence closure coincides with the invariant relation. -/
def is_universal_proof_graph {α : Type} (rho : α → α → Prop) (inv_rel : α → α → Prop) : Prop := ∀ x y, Relation.EqvGen rho x y ↔ inv_rel x y
