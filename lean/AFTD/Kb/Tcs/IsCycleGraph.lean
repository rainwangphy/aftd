import AFTD.Prelude

/-!
# is_cycle_graph

Topic: graphs   Node: 4ce4046b567a

Provenance: original. Related work: Mathlib.Combinatorics.SimpleGraph.CycleGraph

A simple graph C on a finite vertex type V is a cycle graph if it is isomorphic to the standard cycle graph cycleGraph |V| on Fin |V|.
-/

/-- A simple graph C on a finite vertex type V is a cycle graph if it is isomorphic to cycleGraph |V|. -/
def is_cycle_graph {V : Type*} [Fintype V] (C : SimpleGraph V) : Prop := Nonempty (C ≃g SimpleGraph.cycleGraph (Fintype.card V))
