import AFTD.Prelude
import AFTD.Kb.Tcs.ProphetInstance
import AFTD.Kb.Tcs.IsProphetUtility
import AFTD.Kb.Tcs.ProphetExpectedUtility
import AFTD.Kb.Tcs.InformedOptUtility

/-!
# IsInformedGainLowerBound

Topic: online_algorithms   Node: 6f1f45679e20

Provenance: formalization of a published result. Source: arXiv:2612.18802, Sec. 1.1

For an instance inst : ProphetInstance n with n > 0 and a real number δ, IsInformedGainLowerBound hn inst δ holds if for every arrival permutation σ on Fin n and every utility u satisfying IsProphetUtility u with strictly positive prophet expected utility, the informed dynamic program utility informedOptUtility inst σ u is at least (1/2 + δ) times prophetExpectedUtility hn inst u.
-/

/-- Predicate asserting that δ is a lower bound on the informed excess gain Δ(I). -/
def IsInformedGainLowerBound {n : ℕ} (hn : 0 < n) (inst : ProphetInstance n) (δ : ℝ) : Prop := ∀ (σ : Equiv.Perm (Fin n)) (u : NNReal → NNReal), IsProphetUtility u →
    0 < prophetExpectedUtility hn inst u →
      (1 / 2 + δ) * prophetExpectedUtility hn inst u ≤ informedOptUtility inst σ u
