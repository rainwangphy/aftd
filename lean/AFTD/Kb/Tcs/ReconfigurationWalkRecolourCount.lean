import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphReconfigurationGraph

/-!
# reconfiguration_walk_recolour_count

Topic: graphs   Node: c83c5ae96bac

Provenance: helper lemma. step towards op_4533_stability_threshold_bipartite

The number of times a walk in the k-reconfiguration graph of G moves a vertex v, i.e. the number of steps i < w.length at which the colouring changes colour at v.
-/

/-- Number of walk steps at which the colouring at v changes. -/
noncomputable def reconfiguration_walk_recolour_count {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {α β : G.Coloring (Fin k)} (w : (simple_graph_reconfiguration_graph G k).Walk α β) (v : V) : ℕ := ((Finset.range w.length).filter (fun i => (w.getVert i) v ≠ (w.getVert (i + 1)) v)).card
