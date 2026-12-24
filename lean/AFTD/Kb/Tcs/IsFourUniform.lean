import AFTD.Prelude

/-!
# is_four_uniform

Topic: combinatorics   Node: 5eb442accd09

Provenance: formalization of a published result. Source: arXiv:2612.36690

A hypergraph F is 4-uniform if every edge in F has cardinality 4.
-/

/-- A hypergraph is 4-uniform if every hyperedge has cardinality 4. -/
def is_four_uniform {V : Type*} (F : Finset (Finset V)) : Prop :=
  ∀ e ∈ F, e.card = 4
