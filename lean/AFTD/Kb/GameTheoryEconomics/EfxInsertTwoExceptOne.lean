import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FiniteTwoBonusExceptional
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.IsEfxGoodsAllPairs
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationBundleLastCases
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_insert_two_except_one

Topic: fair_division   Node: 1e15f5a707df

Provenance: formalization of a published result. Source: GitHub note 'Four-agent EFX0: a weak-order bottom layer with one free observer' (github.com/Nara3544/efx-four-agents-ten-goods, bottom-layer/README.md, 15 December 2026 revision), section 'A direct proof for one or two new goods and any number of agents': the same statement for two new goods, any number of agents and one unrestricted agent, proved by hand there; reference 12 of https://hexagonmath.org/2612.11073v1. OP-7. The Lean proof here goes through an assignment lemma for matrices and is a formalization of that result.

For any numbers m,n of old goods and agents, fix an exceptional agent e and nonnegative additive item values for m+2 goods. Suppose each agent other than e values each of the two last goods no more than any old good. For any EFX assignment of the first m goods, there are a permutation of the agents and recipients r,s of the two new goods, possibly equal, such that reassigning every old good by the inverse permutation of its old owner and giving the two new goods respectively to r and s yields a complete EFX allocation weakly improving every original utility. Agent e weakly prefers her resulting bundle to each of the bundles going to r and s even without deletion. EFX tests every deletion, including of a zero-valued good.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

theorem efx_insert_two_except_one {m n : ℕ} (u : Fin n → Fin (m+2) → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (e : Fin n)
    (hsmall₀ : ∀ i, i ≠ e → ∀ g : Fin m,
      u i (Fin.last m).castSucc ≤ u i g.castSucc.castSucc)
    (hsmall₁ : ∀ i, i ≠ e → ∀ g : Fin m,
      u i (Fin.last (m+1)) ≤ u i g.castSucc.castSucc)
    (σ : Fin m → Fin n) (hσ : is_efx_goods (fun i g => u i g.castSucc.castSucc) σ) :
    ∃ (p : Equiv.Perm (Fin n)) (r s : Fin n),
      let τ : Fin (m+2) → Fin n := Fin.lastCases s (Fin.lastCases r (fun g => p.symm (σ g)))
      is_efx_goods u τ ∧
      (∀ i, additive_valuation (fun g : Fin m => u i g.castSucc.castSucc) (bundle_of σ i) ≤
        additive_valuation (u i) (bundle_of τ i)) ∧
      (additive_valuation (u e) (bundle_of τ r) ≤ additive_valuation (u e) (bundle_of τ e)) ∧
      (additive_valuation (u e) (bundle_of τ s) ≤ additive_valuation (u e) (bundle_of τ e)) := by
  classical
  letI : Nonempty (Fin n) := ⟨e⟩
  let w (i j : Fin n) := additive_valuation (fun g : Fin m => u i g.castSucc.castSucc)
    (bundle_of σ j)
  let a (i : Fin n) := u i (Fin.last m).castSucc
  let b (i : Fin n) := u i (Fin.last (m+1))
  obtain ⟨p,r,s,hI,hA,hB,hEr,hEs⟩ := finite_two_bonus_exceptional e w a b
    (fun i => hu i _) (fun i => hu i _)
  let τ₀ : Fin m → Fin n := fun g => p.symm (σ g)
  let τ₁ : Fin (m+1) → Fin n := Fin.lastCases r τ₀
  let τ : Fin (m+2) → Fin n := Fin.lastCases s τ₁
  have hval (i j : Fin n) : additive_valuation (u i) (bundle_of τ j) =
      w i (p j) + (if j = r then a i else 0) + (if j = s then b i else 0) := by
    dsimp [τ,τ₁,τ₀]
    rw [additive_valuation_bundle_last_cases, additive_valuation_bundle_last_cases,
      bundle_of_permute_agents]
    simp only [w,a,b,eq_comm]
  have hown (i : Fin n) : w i i ≤ additive_valuation (u i) (bundle_of τ i) := by
    rw [hval]
    exact hI i
  have hr : additive_valuation (u e) (bundle_of τ r) ≤
      additive_valuation (u e) (bundle_of τ e) := by
    rw [hval,hval,if_pos rfl]
    exact hEr
  have hs : additive_valuation (u e) (bundle_of τ s) ≤
      additive_valuation (u e) (bundle_of τ e) := by
    rw [hval,hval,if_pos rfl]
    exact hEs
  have htrim₀ (i : Fin n) (hi : i ≠ r) :
      additive_valuation (u i) (bundle_of τ r) - a i ≤
        additive_valuation (u i) (bundle_of τ i) := by
    rw [hval,hval,if_pos rfl]
    linarith only [hA i hi]
  have htrim₁ (i : Fin n) (hi : i ≠ s) :
      additive_valuation (u i) (bundle_of τ s) - b i ≤
        additive_valuation (u i) (bundle_of τ i) := by
    rw [hval,hval,if_pos rfl]
    linarith only [hB i hi]
  refine ⟨p,r,s,?_,hown,hr,hs⟩
  change is_efx_goods u τ
  intro i j hij g hg
  have hg' : τ g = j := by simpa [bundle_of] using hg
  rw [additive_valuation_erase_of_mem _ _ _ hg]
  rcases Fin.eq_castSucc_or_eq_last g with ⟨g₁,rfl⟩|rfl
  · rcases Fin.eq_castSucc_or_eq_last g₁ with ⟨g₀,rfl⟩|rfl
    · by_cases hjr : j = r
      · have hi : i ≠ r := by simpa only [hjr] using hij
        rw [hjr]
        by_cases he : i = e
        · subst i
          exact (sub_le_self _ (hu _ _)).trans hr
        exact (sub_le_sub_left (hsmall₀ i he g₀) _).trans (htrim₀ i hi)
      by_cases hjs : j = s
      · have hi : i ≠ s := by simpa only [hjs] using hij
        rw [hjs]
        by_cases he : i = e
        · subst i
          exact (sub_le_self _ (hu _ _)).trans hs
        exact (sub_le_sub_left (hsmall₁ i he g₀) _).trans (htrim₁ i hi)
      have hold : g₀ ∈ bundle_of σ (p j) := by
        simpa [τ,τ₁,τ₀,bundle_of,Equiv.symm_apply_eq] using hg'
      have h := is_efx_goods_all_pairs (fun i (g : Fin m) => u i g.castSucc.castSucc)
        (fun i g => hu i _) σ hσ i (p j) g₀ hold
      rw [additive_valuation_erase_of_mem _ _ _ hold] at h
      change w i (p j) - u i g₀.castSucc.castSucc ≤ w i i at h
      rw [hval]
      simp only [if_neg hjr,if_neg hjs,add_zero]
      exact h.trans (hown i)
    · have howner : r = j := by simpa [τ,τ₁,τ₀] using hg'
      have hi : i ≠ r := by simpa only [← howner] using hij
      rw [← howner]
      exact htrim₀ i hi
  · have howner : s = j := by simpa [τ] using hg'
    have hi : i ≠ s := by simpa only [← howner] using hij
    rw [← howner]
    exact htrim₁ i hi
