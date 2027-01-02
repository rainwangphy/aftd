import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxEfficientPricedRound
import AFTD.Kb.GameTheoryEconomics.EfxEfficientIntersectingObjections
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxEnvyFreeParetoRound
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation

/-!
# efx_efficient_intersecting_round

Topic: fair_division   Node: 8a8cbe06146b

Provenance: helper lemma. OP-7, IN-4019. Steps 70, 72 and 75. Compare arXiv:2612.45371 Section 4 on completion, arXiv:2612.11073 on universally small goods and arXiv:2102.10654 Section 4 on charity. Positive direction with one spare.

For any positive number of agents with nonnegative additive utilities, a partial EFX assignment with at most one unassigned good, Pareto efficient for its multiset of sizes, extends to EFX retaining all assigned goods when no two ordinary envy edges have disjoint endpoints.
-/

set_option maxHeartbeats 1400000
open Finset EfxTwin EfxCollision EfxRound

theorem efx_efficient_intersecting_round {m n : ℕ} (hn : 0 < n) (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (X : Fin n → Bag m) (U : Bag m)
    (dis : is_partial_allocation X) (fair : ∀ i j, i ≠ j → Pass (u i) (X i) (X j))
    (free : ∀ i, Disjoint U (X i)) (full : ∀ g, g ∈ U ∨ ∃ i, g ∈ X i)
    (opt : FullEff u X univ) (cnt : U.card ≤ 1) (star : Intersect u X univ) :
    ∃ σ, is_efx_goods u σ ∧ ∀ i, X i ⊆ bundle_of σ i := by
  obtain ⟨σ,h,keep⟩ := efx_efficient_priced_round u hu X U dis fair free full opt
    (fun _ _ => ⟨univ,by simpa using cnt.trans hn,star,fun i no => (no (mem_univ _)).elim,
      fun h => (h.not_ge cnt).elim⟩)
  exact ⟨σ,h,fun i => (keep i).1⟩
