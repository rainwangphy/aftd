import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxVacancy
import AFTD.Kb.GameTheoryEconomics.EfxJointVacancy
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.EfxSeated
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_vacancy_release

Topic: fair_division   Node: ae2130744c08

Provenance: helper lemma. OP-7. General number of agents, arXiv:2612.45371 §3, Definition 5 and Proposition 6(iii,iv). The free slots are indexed by the unseated agents.

In the absence of complete EFX, each vacancy extends to a jointly vacant pair whose second bundle after some deletion is strictly preferred by the distinguished agent.
-/

theorem efx_vacancy_release {n m : ℕ} (u : Fin n → Fin m → ℝ) (r : Fin n)
    (hno : ¬ ∃ σ, is_efx_goods u σ) {S} (hs : efx_vacancy u r S) :
    ∃ B, efx_joint_vacancy u r S B ∧ ∃ g ∈ B,
      additive_valuation (u r) S < additive_valuation (u r) (B.erase g) := by
  obtain ⟨σ,rfl,h⟩ := hs
  have hn : ¬ efx_seated u σ r := fun hr => hno ⟨σ,fun i =>
    if hi : i = r then hi.symm ▸ hr else h i hi⟩
  unfold efx_seated at hn
  push Not at hn
  obtain ⟨b,hb,g,hg,hlt⟩ := hn
  exact ⟨bundle_of σ b, ⟨σ,b,Ne.symm hb,rfl,rfl,fun i hi _ => h i hi⟩,g,hg,hlt⟩
