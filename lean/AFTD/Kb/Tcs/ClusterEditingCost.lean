import AFTD.Prelude

/-!
# cluster_editing_cost

Topic: graphs   Node: 3f0274246a4d

Provenance: formalization of a published result. Source: arXiv:2612.12043 Section 1

The cluster editing cost of a vertex partition P with respect to G is the cardinality of the symmetric difference of G.edgeFinset and the edge set of the cluster graph defined by P.
-/

/-- The cluster editing cost of a vertex partition P with respect to G. -/
noncomputable def cluster_editing_cost {V : Type*} [Fintype V] (G : SimpleGraph V) (P : Setoid V) : ℕ := open scoped Classical in (symmDiff G.edgeFinset (SimpleGraph.fromRel P.r).edgeFinset).card
