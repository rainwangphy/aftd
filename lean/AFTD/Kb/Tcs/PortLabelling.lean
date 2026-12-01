import AFTD.Prelude

/-!
# PortLabelling

Topic: distributed   Node: cd10b3ed7947

Provenance: formalization of a published result. Source: arXiv:2611.37095, Section 1.2

A port labelling on a finite simple graph assigns to each vertex u a bijection between its neighbors and Fin (G.degree u).
-/

/-- A port labelling of a simple graph assigns local port numbers to incident edges at each vertex. -/
def PortLabelling {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] := ∀ u : V, {v : V // G.Adj u v} ≃ Fin (G.degree u)
