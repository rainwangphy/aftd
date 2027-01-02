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
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods

/-!
# efx_release_completion

Topic: fair_division   Node: 5f8b5c9d3c86

Provenance: original. Related work: OP-7, IN-4063. Compare efx_reserved_pile_iff, efx_hall_pile_start and the envy cycle argument used in finite_envy_cycle_improvement. Contrast arXiv:2102.10654 §4, arXiv:2612.45371 §7. Experiment 103668. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

For any natural n,m, strictly positive real values u on Fin n by Fin m and agent e, assume EfxRelease.best 1 u e X. The other agents have nonempty mutually EFX bundles that are Pareto maximal among such assignments leaving at least three goods free in X e. If any proper subset T of X e satisfies EfxRelease.cap u e X e T, meaning that e values T at least as highly as every single deletion from each occupied bundle, there exists a complete assignment σ with is_efx_goods u σ.
-/

set_option maxHeartbeats 1600000
open Finset EfxTwin EfxDeficit EfxRelease
open Finset EfxTwin EfxRelease

theorem efx_release_completion {n m : ℕ} {u : EfxRelease.Row n m} {e : Fin n}
    {X : EfxRelease.Table n m} (hu : ∀ i g, 0 < u i g) (opt : best 1 u e X)
    {T : Bag m} (sub : T ⊂ X e) (ce : cap u e X e T) :
    ∃ σ, is_efx_goods u σ := by
  have big := opt.2.1
  obtain ⟨Y,U,a,dis,fair,free,full,_,sz,ok⟩ :=
    efx_release_reserve hu opt (by omega) sub.1 (card_lt_card sub) ce
  have ready : EfxDepth.Ready u Y U 1 :=
    EfxDepth.singleton_iff.mpr (fun g h => ⟨a,ok g h⟩)
  obtain ⟨σ,hs,_⟩ := efx_spare_offers u (fun i g => (hu i g).le) Y U dis fair free full
    (ready U Subset.rfl sz.le)
  exact ⟨σ,hs⟩
