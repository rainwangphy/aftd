import AFTD.Prelude

/-!
# is_dir_path

Topic: algorithms   Node: f739ab781578

Provenance: original. Related work: arXiv:2611.02154, Section 2

A list of vertices p in a digraph with adjacency relation adj is a directed path from s to t if it is nonempty, starts at s, ends at t, follows directed edges, and has no repeated vertices.
-/

/-- Predicate stating that a list of vertices forms a simple directed path from s to t. -/
def is_dir_path {V : Type*} (adj : V → V → Prop) (p : List V) (s t : V) : Prop := p ≠ [] ∧ p.head? = some s ∧ p.getLast? = some t ∧ p.IsChain adj ∧ p.Nodup
