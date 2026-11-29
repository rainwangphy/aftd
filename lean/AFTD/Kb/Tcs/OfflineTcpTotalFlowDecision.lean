import AFTD.Prelude
import AFTD.Kb.Tcs.OfflineTCPInstance
import AFTD.Kb.Tcs.OfflineTCPSchedule
import AFTD.Kb.Tcs.IsFeasibleOfflineTcpSchedule
import AFTD.Kb.Tcs.OfflineTcpTotalFlowCost
import AFTD.Kb.Tcs.OfflineTCPJob

/-!
# offline_tcp_total_flow_decision

Topic: algorithms   Node: e3c68af122c1

Provenance: formalization of a published result. Source: scout/2611-33678-online-network-design-with-batch-processing.md:1325

The offline TCP total-flow decision problem asks whether there exists a feasible schedule sched for instance I whose total-flow cost is at most L.
-/

/-- The offline TCP total-flow decision problem. -/
def offline_tcp_total_flow_decision (I : OfflineTCPInstance) (L : ℚ) : Prop := ∃ sched : OfflineTCPSchedule I.jobs.length,
    is_feasible_offline_tcp_schedule I sched ∧ offline_tcp_total_flow_cost I sched ≤ L
