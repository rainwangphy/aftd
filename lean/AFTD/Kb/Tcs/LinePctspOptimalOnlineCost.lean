import AFTD.Prelude
import AFTD.Kb.Tcs.LinePcTspInstance
import AFTD.Kb.Tcs.LinePctspBackwardInduction

/-!
# line_pctsp_optimal_online_cost

Topic: online_algorithms   Node: d9cfebe3db9a

Provenance: formalization of a published result. Source: arXiv:2612.40366 Section 5.2

The optimal online expected cost line_pctsp_optimal_online_cost inst for an instance inst, defined as line_pctsp_backward_induction inst inst.n 0 0.
-/

/-- The optimal expected cost achievable by an online algorithm for a line PC-TSP instance. -/
noncomputable def line_pctsp_optimal_online_cost (inst : LinePcTspInstance) : ℝ :=
  line_pctsp_backward_induction inst inst.n 0 0
