import AFTD.Prelude
import AFTD.Kb.Tcs.ProperVertexSubsets
import AFTD.Kb.Tcs.SetConductance

/-!
# graph_conductance

Topic: graphs   Node: 5e87fb0d4799

Provenance: formalization of a published result. Source: arXiv:2612.13221, Section 1

For a finite simple graph G on a finite vertex type V with decidable equality and decidable adjacency, graph_conductance G is the minimum of set_conductance G S over all non-empty proper sub-finsets S of V if any exist, and 0 otherwise.
-/

open Finset in
/-- The conductance of a finite simple graph G. -/
def graph_conductance {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ := if h : (proper_vertex_subsets V).Nonempty then
    (proper_vertex_subsets V).inf' h (set_conductance G)
  else
    0
