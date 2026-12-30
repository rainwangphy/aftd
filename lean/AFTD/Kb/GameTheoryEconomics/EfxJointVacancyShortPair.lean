import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxJointVacancyCard
import AFTD.Kb.GameTheoryEconomics.EfxJointVacancy
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.EfxSeated

/-!
# efx_joint_vacancy_short_pair

Topic: fair_division   Node: 1a5c2d1825ca

Provenance: helper lemma. OP-7, first conditions stage for n ≥ 5. Substitute for the value bound one might try to get from joint-vacancy shrinking.

If no complete EFX allocation exists for a positive additive profile, each jointly vacant pair has disjoint subbundles using at most m−n+1 goods in total, with exactly the same smaller value to the distinguished agent. The subbundles need not themselves be jointly vacant.
-/

theorem efx_joint_vacancy_short_pair {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 < u i g) (hno : ¬ ∃ σ, is_efx_goods u σ) (r : Fin n)
    {A B} (h : efx_joint_vacancy u r A B) :
    ∃ S T, S ⊆ A ∧ T ⊆ B ∧ Disjoint S T ∧
      S.card + T.card + n ≤ m + 1 ∧
      min (additive_valuation (u r) S) (additive_valuation (u r) T) =
        min (additive_valuation (u r) A) (additive_valuation (u r) B) := by
  have dis : Disjoint A B := by
    obtain ⟨σ,b,hb,rfl,rfl,_⟩ := h
    apply Finset.disjoint_left.mpr
    intro g ga gb
    simp only [bundle_of,Finset.mem_filter] at ga gb
    exact hb (gb.2.symm.trans ga.2)
  obtain ⟨hc,hh⟩ := efx_joint_vacancy_card u hu hno r h
  by_cases h' : A.card + B.card + n ≤ m + 1
  · exact ⟨A,B,Finset.Subset.refl _,Finset.Subset.refl _,dis,h',rfl⟩
  rcases hh (by omega) with ⟨g,hg,hv⟩ | ⟨g,hg,hv⟩
  · refine ⟨A.erase g,B,Finset.erase_subset _ _,Finset.Subset.refl _,
      dis.mono_left (Finset.erase_subset _ _),?_,?_⟩
    · rw [Finset.card_erase_of_mem hg]
      have := Finset.card_pos.mpr ⟨g,hg⟩
      omega
    have ha : additive_valuation (u r) B ≤ additive_valuation (u r) A := by
      rw [additive_valuation_erase_of_mem _ _ _ hg] at hv
      exact hv.le.trans (sub_le_self _ (hu r g).le)
    rw [min_eq_right hv.le,min_eq_right ha]
  · refine ⟨A,B.erase g,Finset.Subset.refl _,Finset.erase_subset _ _,
      dis.mono_right (Finset.erase_subset _ _),?_,?_⟩
    · rw [Finset.card_erase_of_mem hg]
      have := Finset.card_pos.mpr ⟨g,hg⟩
      omega
    have ha : additive_valuation (u r) A ≤ additive_valuation (u r) B := by
      rw [additive_valuation_erase_of_mem _ _ _ hg] at hv
      exact hv.le.trans (sub_le_self _ (hu r g).le)
    rw [min_eq_left hv.le,min_eq_left ha]
