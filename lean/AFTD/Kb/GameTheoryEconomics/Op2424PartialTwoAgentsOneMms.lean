import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoAgentEf1OneMms
import AFTD.Kb.GameTheoryEconomics.IsEf1Goods
import AFTD.Kb.GameTheoryEconomics.IsAlphaMmsGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# op_2424_partial_two_agents_one_mms

Topic: fair_division   Node: 93b4400dc85f

Provenance: original. Related work: two_agent_ef1_one_mms

For any natural number m of indivisible goods and any profile of nonnegative additive valuations u : Fin n → Fin m → ℝ for two agents (n = 2), there exists a complete allocation σ : Fin m → Fin 2 that is envy-free up to one good (is_ef1_goods) and achieves the exact 1-maximin share guarantee (is_alpha_mms_goods 1).
-/

/-- Existence of a simultaneous EF1 and exact 1-MMS allocation for two agents with nonnegative additive valuations. -/
theorem op_2424_partial_two_agents_one_mms (m : ℕ)
    (u : Fin 2 → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g) :
    ∃ σ : Fin m → Fin 2, is_ef1_goods u σ ∧ is_alpha_mms_goods 1 u σ := by
  obtain ⟨σ, hef1, hmms⟩ := two_agent_ef1_one_mms m u hu
  refine ⟨σ, hef1, ?_⟩
  intro i
  rw [one_mul]
  exact hmms i
