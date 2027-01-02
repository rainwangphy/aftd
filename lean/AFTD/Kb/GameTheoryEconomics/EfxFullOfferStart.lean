import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxOffersCharityBound
import AFTD.Kb.GameTheoryEconomics.EfxCharitySpareOffersIff
import AFTD.Kb.GameTheoryEconomics.EfxSpareOffers
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation

/-!
# efx_full_offer_start

Topic: fair_division   Node: 8a24c068e8be

Provenance: helper lemma. OP-7, IN-4019. Steps 70, 72 and 75. Compare arXiv:2612.45371 Section 4 on completion, arXiv:2612.11073 on universally small goods and arXiv:2102.10654 Section 4 on charity. Endpoint of the simultaneous offer questions.

For any n≥4, m>n and nonnegative additive values, EfxDepth.Start u (n−3) is equivalent to complete EFX existence.
-/

set_option maxHeartbeats 1400000
open Finset EfxTwin EfxOffer EfxDepth

theorem efx_full_offer_start {n m : ℕ} (hn : 4 ≤ n) (hm : n < m)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g) :
    EfxDepth.Start u (n-3) ↔ ∃ σ, is_efx_goods u σ := by
  rw [efx_charity_spare_offers_iff hn hm u hu]
  constructor
  · rintro ⟨X,U,dis,fair,fr,full,low,e,sz,ok⟩
    exact ⟨X,U,dis,fair,fr,full,low,e,sz,ok U (Subset.refl _) sz⟩
  rintro ⟨X,U,dis,fair,fr,full,low,e,sz,ok⟩
  exact ⟨X,U,dis,fair,fr,full,low,e,sz,EfxDepth.restrict ok _⟩
