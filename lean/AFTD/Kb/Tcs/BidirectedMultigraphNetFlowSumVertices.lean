import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlow

/-!
# bidirected_multigraph_net_flow_sum_vertices

Topic: graphs   Node: bd4a52cb41cf

Provenance: helper lemma. Sanity lemma for bidirected_multigraph_net_flow, used for the parity (balance) condition of OP-3190.

Summing the net flow of φ over all vertices gives the sum over edges e of the two end contributions (±φ e for the src end, ±φ e for the tgt end): positive edges cancel and negative edges contribute ±2φ e.
-/

theorem bidirected_multigraph_net_flow_sum_vertices {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (src tgt : E → V) (srcOut tgtOut : E → Bool) (φ : E → ℤ) :
    ∑ v : V, bidirected_multigraph_net_flow src tgt srcOut tgtOut φ v
      = ∑ e : E, ((if srcOut e then φ e else -φ e) + (if tgtOut e then φ e else -φ e)) := by
  unfold bidirected_multigraph_net_flow
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_add_distrib]
  simp
