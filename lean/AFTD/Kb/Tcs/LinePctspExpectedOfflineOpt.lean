import AFTD.Prelude
import AFTD.Kb.Tcs.LinePcTspInstance
import AFTD.Kb.Tcs.LinePctspOfflineOpt

/-!
# line_pctsp_expected_offline_opt

Topic: online_algorithms   Node: c32c587e23ee

Provenance: formalization of a published result. Source: arXiv:2612.40366 Section 2

The expected offline optimal PC-TSP cost line_pctsp_expected_offline_opt inst for an instance inst, defined as the sum over all realization vectors y : Fin inst.n → Option inst.V of (∏ i : Fin inst.n, inst.pmf i (y i)) * line_pctsp_offline_opt inst y.
-/

/-- The expected offline optimal cost (prophet benchmark) for a line PC-TSP instance. -/
noncomputable def line_pctsp_expected_offline_opt (inst : LinePcTspInstance) : ℝ :=
  letI := inst.fintypeV
  letI := inst.decEqV
  ∑ y : Fin inst.n → Option inst.V, (∏ i : Fin inst.n, inst.pmf i (y i)) * line_pctsp_offline_opt inst y
