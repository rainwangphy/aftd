import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlow

/-!
# bidirected_multigraph_net_flow_zero

Topic: graphs   Node: 41d98c3dd5ba

Provenance: helper lemma. Sanity lemma for bidirected_multigraph_net_flow (OP-3190).

The net flow of the zero edge function at any vertex is 0.
-/

theorem bidirected_multigraph_net_flow_zero {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (v : V) :
    bidirected_multigraph_net_flow src tgt srcOut tgtOut (fun _ => 0) v = 0 := by
  simp [bidirected_multigraph_net_flow]
