import AFTD.Prelude

/-!
# is_chemical_graph

Topic: graphs   Node: 8bb005e5fef0

Provenance: formalization of a published result. Source: arXiv:2612.04745 Sec. 6

A chemical graph is a finite connected simple graph whose vertices each have degree at most 4.
-/

open scoped Classical in
/-- A chemical graph is a connected graph of maximum degree at most 4. -/
def is_chemical_graph {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := G.Connected ∧ ∀ v, G.degree v ≤ 4
