import AFTD.Prelude
import AFTD.Kb.Tcs.BoundedMemoryPolicy
import AFTD.Kb.Tcs.PolicyStopProb

/-!
# policyUtilityOnValues

Topic: online_algorithms   Node: 95725cbd3eff

Provenance: formalization of a published result. Source: arXiv:2612.18802, Sec. 7

For policy P, permutation σ on Fin n, utility function u : NNReal → NNReal, and value sequence v : Fin n → NNReal, policyUtilityOnValues P σ u v is the sum over t : Fin n of policyStopProb P σ v t times (u (v t) : ℝ).
-/

/-- The realized expected utility of a policy on a fixed sequence of item values. -/
def policyUtilityOnValues {n B : ℕ} (P : BoundedMemoryPolicy n B) (σ : Equiv.Perm (Fin n))
    (u : NNReal → NNReal) (v : Fin n → NNReal) : ℝ := ∑ t : Fin n, (policyStopProb P σ v t) * (u (v t) : ℝ)
