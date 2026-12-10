import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull

/-!
# tree_core_interval_basepoint

Topic: graphs   Node: 8e4eafc4e2b6

Provenance: helper lemma. step towards fixed_core_first_pair_signed_anchor_split

In a finite tree, if `z` lies between `u` and `v` (distance-additive), then for any basepoint `a`, `z` lies between `a` and `u` or between `a` and `v`.
-/

open Finset SimpleGraph in
/-- In a tree, a vertex on the geodesic from `u` to `v` lies on the geodesic from `a` to `u` or from `a` to `v`. -/
theorem tree_core_interval_basepoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (ht : G.IsTree) (a u v z : V)
    (hz : G.dist u z + G.dist z v = G.dist u v) :
    G.dist a z + G.dist z u = G.dist a u ∨ G.dist a z + G.dist z v = G.dist a v := by
  obtain ⟨pu, hpu⟩ := ht.connected.exists_isPath a u
  obtain ⟨pv, hpv⟩ := ht.connected.exists_isPath a v
  have hb : ((pu.reverse.append pv).bypass).IsPath := Walk.bypass_isPath _
  have hmem : z ∈ ((pu.reverse.append pv).bypass).support :=
    (tree_metric_path_support ht hb).mpr hz
  have h2 := Walk.support_bypass_subset_support _ hmem
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at h2
  rcases h2 with h | h
  · exact Or.inl ((tree_metric_path_support ht hpu).mp h)
  · exact Or.inr ((tree_metric_path_support ht hpv).mp h)
