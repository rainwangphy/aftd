import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxEnvyFreeParetoRound
import AFTD.Kb.GameTheoryEconomics.EfxOrderedPairLift
import AFTD.Kb.GameTheoryEconomics.EfxEfficientOrderedExtension
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods

/-!
# efx_efficient_extension_iff_ordered

Topic: fair_division   Node: 5599d7ee83c4

Provenance: original. Related work: OP-7, IN-4019. General completion question following efx_envy_free_pareto_round, step 72. Compare arXiv:2612.45371, Theorem 11 on three agents with two reference bundles, and arXiv:2503.01368 on extension with fixed goods. Prescribed-order characterization at each n and k, using experiment 102737.

For any two natural numbers n and k the following assertions are equivalent. First, for every natural m, every strictly positive real profile on n agents and m goods and every disjoint allocation X with exactly k unassigned goods U, assume every agent weakly prefers her own bundle to every old bundle. Require also Pareto efficiency for the multiset of sizes. Explicitly, for every partial disjoint Y in the whole set of m goods and every permutation p with |Y(i)|=|X(p(i))| for all i, if each agent i values Y(i) at least as much as X(i), each i values Y(i) at most as much as X(i). Then some complete EFX allocation retains X(i) at i for all i. Second, for every strictly positive real profile on n agents and k goods and every injective ranking r from agents to natural numbers, some complete EFX allocation has no i envying j for r(i)<r(j).
-/

set_option maxHeartbeats 1400000
open EfxRound Finset

theorem efx_efficient_extension_iff_ordered (n k : ℕ) :
    (∀ (m : ℕ) (u : Fin n → Fin m → ℝ), (∀ i g, 0 < u i g) →
      ∀ (X : Fin n → Finset (Fin m)) (U : Finset (Fin m)), U.card = k →
        is_partial_allocation X → (∀ i j, additive_valuation (u i) (X j) ≤ additive_valuation (u i) (X i)) → (∀ i, Disjoint U (X i)) →
        (∀ g, g ∈ U ∨ ∃ i, g ∈ X i) → (∀ (Y : Fin n → Finset (Fin m)) (p : Equiv.Perm (Fin n)), is_partial_allocation Y →
          (∀ i, Y i ⊆ Finset.univ) → (∀ i, (Y i).card = (X (p i)).card) →
          (∀ i, additive_valuation (u i) (X i) ≤ additive_valuation (u i) (Y i)) →
          ∀ i, additive_valuation (u i) (Y i) ≤ additive_valuation (u i) (X i)) →
        ∃ σ, is_efx_goods u σ ∧ ∀ i, X i ⊆ bundle_of σ i) ↔
    (∀ u : Fin n → Fin k → ℝ, (∀ i g, 0 < u i g) →
      ∀ r : Fin n → ℕ, Function.Injective r →
        ∃ σ, is_efx_goods u σ ∧ ∀ i j, r i < r j →
          additive_valuation (u i) (bundle_of σ j) ≤ additive_valuation (u i) (bundle_of σ i)) := by
  constructor
  · intro extend u hu r _
    obtain ⟨v,X,U,p,pos,dis,_,card,free,full,_,_,_,strict,_,opt,test⟩ :=
      efx_ordered_pair_lift u hu r
    have calm : Calm v X := by
      intro i j
      rcases eq_or_ne i j with rfl|ne
      · exact le_rfl
      exact (strict i j ne).le
    obtain ⟨σ,h,fix⟩ := extend _ v pos X U card dis calm free full opt
    exact ⟨σ ∘ p,test σ h fix⟩
  intro select m u hu X U card dis calm free full opt
  obtain ⟨r,inj,go⟩ := efx_efficient_ordered_extension u (fun i g => (hu i g).le)
    X U dis calm free full opt
  let e : Fin k ≃ ↥U := (Fintype.equivFinOfCardEq (by simpa using card : Fintype.card ↥U = k)).symm
  let p := fun x => (e x).val
  have hi : Function.Injective p := fun _ _ h => e.injective (Subtype.ext h)
  let v := fun i x => u i (p x)
  obtain ⟨τ,hτ,ord⟩ := select v (fun i x => hu i (p x)) r inj
  let B := fun i => (bundle_of τ i).image p
  have db : is_partial_allocation B := by
    intro i j ne
    apply disjoint_left.mpr
    intro g gi gj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp gi
    obtain ⟨y,hy,eq⟩ := mem_image.mp gj
    obtain rfl := hi eq
    exact ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have sub (i) : B i ⊆ U := by
    intro g hg
    obtain ⟨x,_,rfl⟩ := mem_image.mp hg
    exact (e x).property
  have tot : ∀ g ∈ U, ∃ i, g ∈ B i := by
    intro g hg
    obtain ⟨x,hx⟩ := e.surjective ⟨g,hg⟩
    exact ⟨τ x,mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩,congrArg Subtype.val hx⟩⟩
  have val (i) (A : Finset (Fin k)) :
      additive_valuation (u i) (A.image p) = additive_valuation (v i) A :=
    sum_image hi.injOn
  have pass (i j) (ne : i ≠ j) : EfxTwin.Pass (u i) (B i) (B j) := by
    intro g h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    change additive_valuation _ ((Finset.image p _).erase _) ≤ additive_valuation _ (Finset.image p _)
    rw [← image_erase hi,val,val]
    exact hτ i j ne x hx
  have cover (i j) (lt : r i < r j) : EfxTwin.V (u i) (B j) ≤ EfxTwin.V (u i) (B i) := by
    change additive_valuation (u i) (Finset.image p _) ≤ additive_valuation (u i) (Finset.image p _)
    rw [val,val]
    exact ord i j lt
  obtain ⟨σ,h,eq⟩ := go B db sub tot pass cover
  exact ⟨σ,h,fun i => by rw [eq]; exact subset_union_left⟩
