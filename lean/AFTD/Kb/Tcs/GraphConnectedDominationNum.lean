import AFTD.Prelude
import AFTD.Kb.Tcs.GraphIsConnectedDominatingSet

/-!
# graph_connected_domination_num

Topic: graphs   Node: cca1d6caa6d6

Provenance: formalization of a published result. Source: scout/2612-18670-vanishing-domination-ratios-in-graph-covers.md:104

The connected domination number of a simple graph G is the infimum of the cardinalities of all connected dominating sets of G, with values in ℕ∞.
-/

/-- The connected domination number of a graph is the minimum cardinality of a connected dominating set. -/
noncomputable def graph_connected_domination_num {V : Type*} (G : SimpleGraph V) : ℕ∞ := ⨅ (D : Set V) (_ : graph_is_connected_dominating_set G D), D.encard
