import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlow

/-!
# bidirected_multigraph_net_flow_sub

Topic: graphs   Node: 461837824474

Provenance: helper lemma. step towards five_edge_connected_balanced_mod_six_flow_congruent_six_flow_lift

For any edge assignments f and g on a bidirected multigraph, the net flow of f - g at any vertex v equals the net flow of f at v minus the net flow of g at v.
-/

/-- The net flow operation on a bidirected multigraph is additive: the net flow of f - g is the net flow of f minus the net flow of g. -/
theorem bidirected_multigraph_net_flow_sub {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f g : E → ℤ) (v : V) :
    bidirected_multigraph_net_flow src tgt srcOut tgtOut (fun e => f e - g e) v =
    bidirected_multigraph_net_flow src tgt srcOut tgtOut f v -
    bidirected_multigraph_net_flow src tgt srcOut tgtOut g v := by
  unfold bidirected_multigraph_net_flow
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring
