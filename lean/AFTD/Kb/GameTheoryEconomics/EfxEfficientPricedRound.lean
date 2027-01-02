import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxEfficientIntersectingObjections
import AFTD.Kb.GameTheoryEconomics.EfxSpareOffers
import AFTD.Kb.GameTheoryEconomics.EfxEnvyFreeParetoRound
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods

/-!
# efx_efficient_priced_round

Topic: fair_division   Node: 560058b2f769

Provenance: helper lemma. OP-7, IN-4019. Steps 70, 72 and 75. Compare arXiv:2612.45371 Section 4 on completion, arXiv:2612.11073 on universally small goods and arXiv:2102.10654 Section 4 on charity. This recovers efx_envy_free_pareto_round by taking the entire set of agents.

With nonnegative additive utilities, a partial EFX assignment Pareto efficient for its multiset of sizes extends to EFX with at most one new good each under the following condition. For each spare g, choose at least as many potential recipients as there are spare goods. Their ordinary envy edges are pairwise intersecting. Every outsider accepts every deletion from each proposed bundle enlarged by g. If there are multiple spares, each potential recipient values g at least as much as every envy gap she has toward the other recipients.
-/

set_option maxHeartbeats 1400000
open Finset EfxTwin EfxCollision EfxOffer EfxRound

theorem efx_efficient_priced_round {m n : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (X : Fin n → Bag m) (U : Bag m)
    (dis : is_partial_allocation X) (fair : ∀ i j, i ≠ j → Pass (u i) (X i) (X j))
    (free : ∀ i, Disjoint U (X i)) (full : ∀ g, g ∈ U ∨ ∃ i, g ∈ X i)
    (opt : FullEff u X univ)
    (hosts : ∀ g ∈ U, ∃ S : Finset (Fin n), U.card ≤ S.card ∧ Intersect u X S ∧
      (∀ i ∉ S, ∀ j ∈ S, Pass (u i) (X i) (insert g (X j))) ∧
      (1 < U.card → ∀ i ∈ S, ∀ j ∈ S,
        EfxTwin.V (u i) (X j) ≤ EfxTwin.V (u i) (X i) + u i g)) :
    ∃ σ, is_efx_goods u σ ∧ ∀ i, X i ⊆ bundle_of σ i ∧ (bundle_of σ i \ X i).card ≤ 1 := by
  classical
  apply efx_spare_offers u hu X U dis fair free full
  intro g gu T b inj hb
  obtain ⟨S,sz,star,outside,gap⟩ := hosts g gu
  have lt : T.card < U.card :=
    lt_of_le_of_lt (card_le_card_of_injOn b (fun i ht => (hb i ht).1) inj)
      (card_lt_card (erase_ssubset gu))
  have non : (S \ T).Nonempty := by
    apply sdiff_nonempty.mpr
    exact fun sub => (lt.trans_le sz).not_ge (card_le_card sub)
  have st : Intersect u X (S \ T) := by
    intro i hi j hj k hk l hl
    exact star i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1 k (mem_sdiff.mp hk).1 l
      (mem_sdiff.mp hl).1
  obtain ⟨j,jr,all⟩ := efx_efficient_intersecting_objections u X U (S \ T) dis free opt non st
  obtain ⟨js,jt⟩ := mem_sdiff.mp jr
  refine ⟨j,jt,?_⟩
  intro i ne
  by_cases si : i ∈ S
  · by_cases it : i ∈ T
    · have large := (card_pos.mpr (show T.Nonempty from ⟨i,it⟩))
      exact .inr ⟨it,(gap (by omega) i si j js).trans (add_le_add le_rfl (hb i it).2)⟩
    exact .inl (all i (mem_sdiff.mpr ⟨si,it⟩) ne g gu)
  exact .inl (outside i si j js)
