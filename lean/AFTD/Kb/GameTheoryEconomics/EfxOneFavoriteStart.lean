import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxOneFavoriteExists
import AFTD.Kb.GameTheoryEconomics.EfxFavoriteRepresentatives
import AFTD.Kb.GameTheoryEconomics.EfxFirstOfferFromPairs
import AFTD.Kb.GameTheoryEconomics.EfxOffersCharityBound
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods

/-!
# efx_one_favorite_start

Topic: fair_division   Node: af9f433cb4d9

Provenance: helper lemma. OP-7, IN-4034. Steps 84, 86 and 87, with the earlier column test. Compare arXiv:2001.09838 Theorem 4.4 for ratio at most two, arXiv:2612.45371 Sections 4 and 7 and the n+5 result at https://github.com/jb11206/EFX_five-more-goods-than-agents. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiments 103203, 103209 and 103251.

For all n≥5, any subset C of agents and m equal to 2n plus the size of C plus one, with nonnegative real additive values, assume that in every row the smaller of the values of any two distinct items is at most the value of any pair of distinct items. Each agent in C must value every singleton at most as much as every pair of distinct goods. Then EfxDepth.Start u 1 holds. This means disjoint partial EFX with a nonempty unassigned pool of at most n−3 goods covered by each own payment, each spare separately insertable somewhere with every other agent passing all deletions.
-/

set_option maxHeartbeats 1400000
open Finset EfxTwin EfxFavorite

theorem efx_one_favorite_start {n m : ℕ} (hn : 5 ≤ n) (C : Finset (Fin n)) (hm : m = 2*n+C.card+1)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g)
    (special : ∀ i x y, x ≠ y → ∀ P : Finset (Fin m), P.card = 2 →
      min (u i x) (u i y) ≤ additive_valuation (u i) P)
    (soft : ∀ i ∈ C, ∀ x, ∀ P : Finset (Fin m), P.card = 2 →
      u i x ≤ additive_valuation (u i) P) :
    EfxDepth.Start u 1 := by
  classical
  obtain ⟨f,best,pair⟩ := EfxFavorite.chooseFav u (by omega) special
  obtain ⟨D,da,inj,cov⟩ := EfxFavorite.representatives f (univ \ C)
  have sep : Disjoint D C := disjoint_left.mpr fun _ h => (mem_sdiff.mp (da h)).2
  obtain ⟨X,U,_,d,_,a,full,last⟩ := EfxFavorite.build (b:=1) u f C D hu best pair inj
    (fun i h => cov i (mem_sdiff.mpr ⟨mem_univ _,h⟩)) sep soft
    (by omega) (by omega) (by omega) (by omega)
  have dis : is_partial_allocation X :=
    fun i j ne => (d _ (mem_univ i) _ (mem_univ j) ne).1
  have apart (i) := (a i (mem_univ i)).1
  have cover (g) : g ∈ U ∨ ∃ i, g ∈ X i := by simpa using full g (mem_univ g)
  rcases last with ⟨bad,_⟩|⟨_,_,sz,ps⟩|⟨_,sz,j,_,_,_,ok⟩
  · contradiction
  · exact efx_first_offer_from_pairs hn u hu X U dis apart cover
      (fun i => (ps _ (mem_univ i)).1) sz (fun i => (ps _ (mem_univ i)).2)
  refine ⟨X,U,dis,fun i j ne => (d _ (mem_univ i) _ (mem_univ j) ne).2,apart,cover,
    fun i => (a _ (mem_univ i)).2,card_pos.mp (by omega),by omega,EfxDepth.singleton_iff.mpr ?_⟩
  exact fun g hg => ⟨j,fun i => ok g hg i (mem_univ i)⟩
