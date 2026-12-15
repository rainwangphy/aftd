import AFTD.Prelude
import AFTD.Kb.Tcs.BoundedMemoryPolicy
import AFTD.Kb.Tcs.ProphetInstance
import AFTD.Kb.Tcs.PolicyUtilityOnValues

/-!
# policyExpectedUtility

Topic: online_algorithms   Node: f0f5a67c13ab

Provenance: formalization of a published result. Source: arXiv:2612.18802, Sec. 1.1

For an instance inst : ProphetInstance n, a bounded-memory policy P : BoundedMemoryPolicy n B, arrival permutation σ, and utility u : NNReal → NNReal, policyExpectedUtility inst P σ u is the integral over inst.Ω with respect to inst.P of policyUtilityOnValues P σ u (fun t => inst.X (σ t) ω).
-/

/-- The expected utility of a bounded-memory policy on a prophet instance. -/
noncomputable def policyExpectedUtility {n B : ℕ} (inst : ProphetInstance n)
    (P : BoundedMemoryPolicy n B) (σ : Equiv.Perm (Fin n)) (u : NNReal → NNReal) : ℝ := letI := inst.meas
  ∫ ω, policyUtilityOnValues P σ u (fun t => inst.X (σ t) ω) ∂inst.P
