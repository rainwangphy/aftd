import AFTD.Prelude

/-!
# is_proof_graph

Topic: automata   Node: eff128255bb9

Provenance: formalization of a published result. Source: arXiv:2611.37976, Section 1

A parent relation rho is a proof graph with respect to invariant relation inv_rel, root contraction root, destructor lifting destr, and constructor lifting constr if rho is deterministic, every parent path terminates (the converse of rho is well-founded), the equivalence closure of rho is contained in inv_rel, and every edge of rho is a root contraction, a destructor lifting of inv_rel, or a constructor lifting of the equivalence closure of rho.
-/

/-- A proof graph is a deterministic terminating parent relation whose equivalence closure is in the invariant relation and whose edges are grey edges. -/
def is_proof_graph {α : Type} (rho : α → α → Prop) (inv_rel : α → α → Prop)
    (root : α → α → Prop) (destr : (α → α → Prop) → α → α → Prop)
    (constr : (α → α → Prop) → α → α → Prop) : Prop := (∀ x y z, rho x y → rho x z → y = z) ∧
  WellFounded (Function.swap rho) ∧
  (∀ x y, Relation.EqvGen rho x y → inv_rel x y) ∧
  (∀ x y, rho x y → root x y ∨ destr inv_rel x y ∨ constr (Relation.EqvGen rho) x y)
