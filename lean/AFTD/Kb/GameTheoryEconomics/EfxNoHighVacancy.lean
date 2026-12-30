import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxVacancy
import AFTD.Kb.GameTheoryEconomics.EfxJointVacancy
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.EfxVacancyRelease
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem

/-!
# efx_no_high_vacancy

Topic: fair_division   Node: f380e9fed6db

Provenance: helper lemma. OP-7. General number of agents, arXiv:2612.45371 §3, Definition 5 and Proposition 6(iii,iv). The free slots are indexed by the unseated agents.

In a counterexample with the distinguished row nonnegative, any upper bound on the minimum value in every jointly vacant pair bounds every vacancy as well.
-/

theorem efx_no_high_vacancy {n m : ℕ} (u : Fin n → Fin m → ℝ) (r : Fin n)
    (hu : ∀ g, 0 ≤ u r g) (hno : ¬ ∃ σ, is_efx_goods u σ)
    (K : ℝ) (hk : ∀ P Q, efx_joint_vacancy u r P Q →
      min (additive_valuation (u r) P) (additive_valuation (u r) Q) ≤ K)
    {S} (hs : efx_vacancy u r S) : additive_valuation (u r) S ≤ K := by
  obtain ⟨B,hb,g,hg,hlt⟩ := efx_vacancy_release u r hno hs
  rw [additive_valuation_erase_of_mem _ _ _ hg] at hlt
  exact (le_min le_rfl (le_trans hlt.le (sub_le_self _ (hu g)))).trans (hk S B hb)
