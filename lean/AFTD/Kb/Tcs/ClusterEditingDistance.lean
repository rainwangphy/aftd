import AFTD.Prelude

/-!
# cluster_editing_distance

Topic: graphs   Node: 9bd8a56f0edc

Provenance: formalization of a published result. Source: arXiv:2612.12043 Section 1

The cluster editing distance tau(G) of a finite simple graph G is the minimum over all vertex partitions P of the cluster editing cost of P with respect to G.
-/

/-- The cluster editing distance tau(G) of a finite simple graph G. -/
noncomputable def cluster_editing_distance {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := open scoped Classical in sInf (Set.range fun P : Setoid V => (symmDiff G.edgeFinset (SimpleGraph.fromRel P.r).edgeFinset).card)
