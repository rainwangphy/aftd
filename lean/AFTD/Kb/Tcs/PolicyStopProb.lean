import AFTD.Prelude
import AFTD.Kb.Tcs.BoundedMemoryPolicy
import AFTD.Kb.Tcs.PolicyStateSeq

/-!
# policyStopProb

Topic: online_algorithms   Node: d7b14cfc6bc7

Provenance: formalization of a published result. Source: arXiv:2612.18802, Sec. 7

For policy P, permutation σ on Fin n, value sequence v : Fin n → NNReal, and arrival step t : Fin n, policyStopProb P σ v t is the probability that P stops at step t, equal to the acceptance probability P.accept (policyStateSeq P σ v t) t (σ t) (v t) multiplied by the product over all j : Fin n with j < t of (1 - P.accept (policyStateSeq P σ v j) j (σ j) (v j)).
-/

/-- The probability that a policy stops at step t on a fixed realization of values. -/
def policyStopProb {n B : ℕ} (P : BoundedMemoryPolicy n B) (σ : Equiv.Perm (Fin n))
    (v : Fin n → NNReal) (t : Fin n) : ℝ := (P.accept (policyStateSeq P σ v t.val) t (σ t) (v t)) *
    ∏ j : Fin n, (if j < t then 1 - P.accept (policyStateSeq P σ v j.val) j (σ j) (v j) else 1)
