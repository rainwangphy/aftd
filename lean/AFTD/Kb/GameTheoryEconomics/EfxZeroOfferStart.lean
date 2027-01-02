import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxOffersCharityBound
import AFTD.Kb.GameTheoryEconomics.EfxCharitySpareOffersIff
import AFTD.Kb.GameTheoryEconomics.EfxPartialThreeLessCharity
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxSpareOffers
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal

/-!
# efx_zero_offer_start

Topic: fair_division   Node: 3877acbddb2a

Provenance: helper lemma. OP-7, IN-4019. Steps 70, 72 and 75. Compare arXiv:2612.45371 Section 4 on completion, arXiv:2612.11073 on universally small goods and arXiv:2102.10654 Section 4 on charity. Base of the simultaneous offer questions.

For any n≥4, m>n and nonnegative additive values EfxDepth.Start u 0 holds. In particular charity with at most n−3 spare goods can be required to have at least one unallocated good.
-/

set_option maxHeartbeats 1400000
open Finset EfxTwin EfxOffer EfxDepth

theorem efx_zero_offer_start {n m : ℕ} (hn : 4 ≤ n) (hm : n < m)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g) : EfxDepth.Start u 0 := by
  classical
  obtain ⟨X,dis,fair,low,sz⟩ := efx_partial_three_less_charity hn u hu
  let U := EfxReach.spare X
  have fr (i) : Disjoint U (X i) :=
    disjoint_left.mpr fun _ gu => (mem_filter.mp gu).2 i
  have full (g) : g ∈ U ∨ ∃ i, g ∈ X i := by
    by_cases h : ∃ i, g ∈ X i
    · exact .inr h
    exact .inl (mem_filter.mpr ⟨mem_univ _,fun i gi => h ⟨i,gi⟩⟩)
  by_cases e : U.Nonempty
  · refine ⟨X,U,dis,fair,fr,full,low,e,sz,?_⟩
    intro W _ size g gw
    exact ((card_pos.mpr (show W.Nonempty from ⟨g,gw⟩)).not_ge size).elim
  obtain ⟨σ,h,_⟩ := efx_spare_offers u hu X U dis fair fr full (fun g gu => (e ⟨g,gu⟩).elim)
  obtain ⟨Z,L,d,f,r,c,a,b,j,o⟩ := (efx_charity_spare_offers_iff hn hm u hu).mp ⟨σ,h⟩
  exact ⟨Z,L,d,f,r,c,a,b,j,EfxDepth.restrict o 0⟩
