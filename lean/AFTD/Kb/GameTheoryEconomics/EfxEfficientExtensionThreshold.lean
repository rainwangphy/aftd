import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxEnvyFreeParetoRound
import AFTD.Kb.GameTheoryEconomics.EfxOrderedPairLift
import AFTD.Kb.GameTheoryEconomics.EfxSerialFailureAll
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods

/-!
# efx_efficient_extension_threshold

Topic: fair_division   Node: be31ad4425c3

Provenance: original. Related work: OP-7, IN-4019. General completion question following efx_envy_free_pareto_round, step 72. Compare arXiv:2612.45371, Theorem 11 on three agents with two reference bundles, and arXiv:2503.01368 on extension with fixed goods. Sharpness for the one-round result, using the earlier efx_serial_choice_obstruction and experiment 102737.

Fix n at least three and a natural bound t. For every strictly positive additive profile and strictly envy-free partial assignment of pairs, Pareto efficient among all assignments of pairs and with every agent strictly preferring her own pair to the whole pool of unassigned goods, complete EFX retaining every assigned item is guaranteed whenever at most t goods are unassigned if and only if t≤n.
-/

set_option maxHeartbeats 1400000
open EfxRound Finset

theorem efx_efficient_extension_threshold (n t : ℕ) (hn : 3 ≤ n) :
    (∀ (m : ℕ) (u : Fin n → Fin m → ℝ), (∀ i g, 0 < u i g) →
      ∀ (X : Fin n → Finset (Fin m)) (U : Finset (Fin m)), U.card ≤ t →
        is_partial_allocation X → (∀ i, (X i).card = 2) →
        (∀ i j, i ≠ j → additive_valuation (u i) (X j) < additive_valuation (u i) (X i)) →
        (∀ i, additive_valuation (u i) U < additive_valuation (u i) (X i)) →
        (∀ i, Disjoint U (X i)) → (∀ g, g ∈ U ∨ ∃ i, g ∈ X i) →
        FullEff u X univ → ∃ σ, is_efx_goods u σ ∧ ∀ i, X i ⊆ bundle_of σ i) ↔ t ≤ n := by
  constructor
  · intro all
    by_contra! high
    obtain ⟨u,hu,no⟩ := efx_serial_failure_all n hn
    obtain ⟨v,X,U,p,pos,dis,pairs,card,free,full,_,_,_,strict,low,opt,test⟩ :=
      efx_ordered_pair_lift u hu Fin.val
    obtain ⟨σ,h,fix⟩ := all _ v pos X U (by omega) dis pairs strict low free full opt
    exact no ⟨σ ∘ p, test σ h fix⟩
  intro bound m u hu X U size dis _ strict _ free full opt
  have calm : Calm u X := by
    intro i j
    rcases eq_or_ne i j with rfl|ne
    · exact le_rfl
    exact (strict i j ne).le
  obtain ⟨σ,h,fix⟩ := efx_envy_free_pareto_round u (fun i g => (hu i g).le) X U
    dis calm free full (size.trans bound) opt
  exact ⟨σ,h,fun i => (fix i).1⟩
