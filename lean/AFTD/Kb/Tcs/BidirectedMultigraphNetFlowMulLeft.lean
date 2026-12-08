import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlow

/-!
# bidirected_multigraph_net_flow_mul_left

Topic: graphs   Node: f9eccdf99ab6

Provenance: helper lemma. step towards five_edge_connected_balanced_mod_six_flow_congruent_six_flow_lift

For any edge assignment f and integer scalar c on a bidirected multigraph, the net flow of c * f at any vertex v equals c times the net flow of f at v.
-/

/-- The net flow operation on a bidirected multigraph respects scalar multiplication on the left. -/
theorem bidirected_multigraph_net_flow_mul_left {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (c : ℤ) (f : E → ℤ) (v : V) :
    bidirected_multigraph_net_flow src tgt srcOut tgtOut (fun e => c * f e) v =
    c * bidirected_multigraph_net_flow src tgt srcOut tgtOut f v := by
  unfold bidirected_multigraph_net_flow
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring
