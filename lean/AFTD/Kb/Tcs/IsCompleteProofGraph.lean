import AFTD.Prelude

/-!
# is_complete_proof_graph

Topic: automata   Node: d75ab56ad666

Provenance: formalization of a published result. Source: arXiv:2611.37976, Section 1

A binary relation rho on alpha is complete with respect to a relation predicate is_pg if is_pg rho holds and for every binary relation beta on alpha satisfying is_pg beta, if rho is a subrelation of beta (rho x y implies beta x y for all x y), then beta is a subrelation of rho (beta x y implies rho x y for all x y).
-/

/-- A proof graph is complete if it admits no proper proof graph extension. -/
def is_complete_proof_graph {α : Type} (is_pg : (α → α → Prop) → Prop) (rho : α → α → Prop) : Prop := is_pg rho ∧ ∀ beta : α → α → Prop, is_pg beta → (∀ x y, rho x y → beta x y) → (∀ x y, beta x y → rho x y)
