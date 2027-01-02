import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxReleaseReserve
import AFTD.Kb.GameTheoryEconomics.EfxReleaseSingleton
import AFTD.Kb.GameTheoryEconomics.EfxReleaseBasis
import AFTD.Kb.GameTheoryEconomics.FiniteEnvyCycleImprovement
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxOffersCharityBound
import AFTD.Kb.GameTheoryEconomics.EfxSpareOffers

/-!
# efx_release_obstruction

Topic: fair_division   Node: 5365872f1fc0

Provenance: helper lemma. OP-7, IN-4063. Compare efx_reserved_pile_iff, efx_hall_pile_start and the envy cycle argument used in finite_envy_cycle_improvement. Contrast arXiv:2102.10654 §4, arXiv:2612.45371 §7. Experiment 103668. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

For natural n,m,k with n+k+1 ≤ m and 1 ≤ k ≤ n−3 and strictly positive real values u, suppose there is no depth-one start (¬ EfxDepth.Start u 1). For every e in Fin n the following two claims hold. Use the definitions of EfxRelease. A table X with best k u e X partitions all goods into nonempty occupied bundles for the agents other than e and a free pile X e of at least k+2 goods. The occupied bundles are mutually EFX. No other such table gives all occupied agents weakly more and one strictly more. There exists X with best k u e X. For every X with best k u e X and |X e| ≥ 2k+1, there is an agent j different from e and a good g in X j such that for every T contained in X e with |T|+k ≤ |X e|, agent e values T strictly below X j with g removed, comparing by EfxRelease.val u e.
-/

set_option maxHeartbeats 1600000
open Finset EfxTwin EfxDeficit EfxRelease
open Finset EfxTwin EfxRelease

theorem efx_release_obstruction {n m k : ℕ} (hm : n+k+1 ≤ m)
    (pos : 1 ≤ k) (fits : k ≤ n-3)
    (u : EfxRelease.Row n m) (hu : ∀ i g, 0 < u i g) (bad : ¬ EfxDepth.Start u 1) (e : Fin n) :
    (∃ X, best k u e X) ∧
    ∀ X, best k u e X → 2*k+1 ≤ (X e).card →
      ∃ j, j ≠ e ∧ ∃ g ∈ X j, ∀ T ⊆ X e, T.card + k ≤ (X e).card →
        val u e T < val u e ((X j).erase g) := by
  classical
  refine ⟨(efx_release_basis hm u hu e).1,fun X opt big => ?_⟩
  let F := (X e).powersetCard ((X e).card-k)
  obtain ⟨W,sw,lw⟩ := exists_subset_card_eq (s:=X e) (n:=(X e).card-k) (by omega)
  obtain ⟨B,bm,mx⟩ := F.exists_max_image (val u e) ⟨W,mem_powersetCard.mpr ⟨sw,lw⟩⟩
  obtain ⟨sb,lb⟩ := mem_powersetCard.mp bm
  have fail : ¬cap u e X e B := by
    intro ce
    obtain ⟨Y,U,a,d,f,free,full,lo,sz,ok⟩ := efx_release_reserve hu opt big sb (by omega) ce
    exact bad ⟨Y,U,d,f,free,full,lo,card_pos.mp (by omega),by omega,
      EfxDepth.singleton_iff.mpr (fun g h => ⟨a,ok g h⟩)⟩
  unfold cap Pass at fail
  push Not at fail
  obtain ⟨j,je,g,gj,gt⟩ := fail
  refine ⟨j,je,g,gj,?_⟩
  intro T st len
  obtain ⟨V,tv,sv,lv⟩ := exists_subsuperset_card_eq st
    (show T.card ≤ (X e).card-k by omega) (by omega)
  exact ((monotone hu e tv).trans (mx _ (mem_powersetCard.mpr ⟨sv,lv⟩))).trans_lt gt
