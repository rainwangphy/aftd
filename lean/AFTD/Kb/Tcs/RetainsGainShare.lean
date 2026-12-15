import AFTD.Prelude
import AFTD.Kb.Tcs.BoundedMemoryPolicy
import AFTD.Kb.Tcs.ProphetInstance
import AFTD.Kb.Tcs.IsProphetUtility
import AFTD.Kb.Tcs.ProphetExpectedUtility
import AFTD.Kb.Tcs.PolicyExpectedUtility

/-!
# RetainsGainShare

Topic: online_algorithms   Node: a03a69befcb5

Provenance: formalization of a published result. Source: arXiv:2612.18802, Sec. 1.1

For an instance inst : ProphetInstance n with n > 0, policy P : BoundedMemoryPolicy n B, and real numbers c and δ, RetainsGainShare hn inst P c δ holds if for every arrival permutation σ and every utility u satisfying IsProphetUtility u with strictly positive prophet expected utility, policyExpectedUtility inst P σ u is at least (1/2 + c * δ) times prophetExpectedUtility hn inst u.
-/

/-- Predicate that policy P retains at least a c fraction of the informed gain δ. -/
def RetainsGainShare {n B : ℕ} (hn : 0 < n) (inst : ProphetInstance n)
    (P : BoundedMemoryPolicy n B) (c δ : ℝ) : Prop := ∀ (σ : Equiv.Perm (Fin n)) (u : NNReal → NNReal), IsProphetUtility u →
    0 < prophetExpectedUtility hn inst u →
      (1 / 2 + c * δ) * prophetExpectedUtility hn inst u ≤ policyExpectedUtility inst P σ u
