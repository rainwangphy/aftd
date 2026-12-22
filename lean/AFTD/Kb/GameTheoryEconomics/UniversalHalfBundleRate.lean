import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery

/-!
# universal_half_bundle_rate

Topic: fair_division   Node: de258cfde1ae

Provenance: original. Related work: OP-4146, proposed here. Compare arXiv:2612.31277, Lemma 3.1 and Appendix A, on success relative to the AnyPrice share.

A real rate c is universal if for every n ≥ 2 and every finite number m of items the following holds. For any positive entitlements summing to one, normalized (zero on the empty set), monotone nonnegative subadditive valuations, and prescribed distributions on bundles for which the probability of containing any given good is at most the corresponding agent’s entitlement, there exists a half_bundle_lottery for these valuations and distributions at rate c.
-/

def universal_half_bundle_rate (c : ℝ) : Prop :=
  ∀ (n m : ℕ), 2 ≤ n → ∀ (b : Fin n → ℝ) (v p : Fin n → Finset (Fin m) → ℝ),
    (∀ i, 0 < b i) → (∑ i, b i) = 1 →
    (∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) →
    (∀ i, p i ∈ Lottery ℝ (Finset (Fin m))) →
    (∀ i e, (∑ S : Finset (Fin m), if e ∈ S then p i S else 0) ≤ b i) →
    half_bundle_lottery v p c
