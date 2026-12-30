import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxJointVacancy
import AFTD.Kb.GameTheoryEconomics.EfxSeated
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_joint_vacancy_comm

Topic: fair_division   Node: 878e4f16ba71

Provenance: helper lemma. OP-7, conditions stage. Compare arXiv:2612.45371 Theorem 9(i) for three agents and Proposition 6(i) for two seated helpers. The construction adapts arXiv:2002.05119, Table 3, and the two additional goods of the earlier AFTD four-agent campaign. Only the lower-dimensional assertions are in the former paper.

Exchanging the named free bundles preserves joint vacancy.
-/

theorem efx_joint_vacancy_comm {n m : ℕ} (u : Fin n → Fin m → ℝ) (r : Fin n)
    {A B} (h : efx_joint_vacancy u r A B) : efx_joint_vacancy u r B A := by
  obtain ⟨σ,b,hb,hA,hB,h⟩ := h
  let p := Equiv.swap r b
  refine ⟨fun g => p.symm (σ g),b,hb,?_,?_,?_⟩
  · rw [bundle_of_permute_agents]
    simpa only [p,Equiv.swap_apply_left] using hB
  · rw [bundle_of_permute_agents]
    simpa only [p,Equiv.swap_apply_right] using hA
  intro i hi hib j hij g hg
  have hp : p i = i := Equiv.swap_apply_of_ne_of_ne hi hib
  rw [bundle_of_permute_agents] at hg
  rw [bundle_of_permute_agents,bundle_of_permute_agents,hp]
  exact h i hi hib _ (fun he => hij (p.injective (hp.trans he))) _ hg
