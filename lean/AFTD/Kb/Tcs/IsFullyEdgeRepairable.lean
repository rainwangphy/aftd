import AFTD.Prelude
import AFTD.Kb.Tcs.IsPerfectCode

/-!
# is_fully_edge_repairable

Topic: graphs   Node: c801f2fbacdc

Provenance: formalization of a published result. Source: arXiv:2611.41121, Section 1 (lines 127 and 141)

A simple graph G is fully edge-repairable if G admits at least one perfect code and, for every edge e of G, the graph G - e obtained by deleting edge e also admits at least one perfect code.
-/

/-- A graph G is fully edge-repairable if it admits a perfect code and G - e admits a perfect code for every edge e. -/
def is_fully_edge_repairable {V : Type*} (G : SimpleGraph V) : Prop := (∃ C : Set V, is_perfect_code G C) ∧
    ∀ e ∈ G.edgeSet, ∃ D : Set V, is_perfect_code (G.deleteEdges {e}) D
