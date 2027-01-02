import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# graph_edge_orientation

Topic: graphs   Node: 48ce10bad41b

Provenance: formalization of a published result. Source: arXiv:2612.51032, Section IV

An edge orientation of a finite simple graph G assigns to each undirected edge e a directed pair of endpoints belonging to e.
-/

/-- An orientation of the edges of a finite simple graph, assigning an ordered pair of endpoints to each edge. -/
abbrev graph_edge_orientation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Type _ := { σ : G.edgeFinset → V × V // ∀ e, s((σ e).1, (σ e).2) = e.val }
