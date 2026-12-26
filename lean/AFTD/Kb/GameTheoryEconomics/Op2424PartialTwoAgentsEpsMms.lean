import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Op2424PartialTwoAgentsOneMms
import AFTD.Kb.GameTheoryEconomics.IsAlphaMmsGoodsMonoAlpha
import AFTD.Kb.GameTheoryEconomics.IsAlphaMmsGoods
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsEf1Goods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# op_2424_partial_two_agents_eps_mms

Topic: fair_division   Node: 2e6370b1ec2a

Provenance: original. Related work: two_agent_ef1_one_mms

For any natural number m of indivisible goods, any two agents with nonnegative additive valuations u : Fin 2 → Fin m → ℝ whose 2-way maximin shares are nonnegative, and any real ε ≥ 0, there exists a complete allocation σ : Fin m → Fin 2 that is envy-free up to one good (is_ef1_goods) and achieves the (1 - ε)-maximin share guarantee (is_alpha_mms_goods (1 - ε)).
-/

/-- Existence of a simultaneous EF1 and (1-ε)-MMS allocation for two agents with nonnegative additive valuations. -/
theorem op_2424_partial_two_agents_eps_mms (m : ℕ)
    (u : Fin 2 → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g) (ε : ℝ)
    (hmms : ∀ i, 0 ≤ maximin_share (additive_valuation (u i)) 2) (hε : 0 ≤ ε) :
    ∃ σ : Fin m → Fin 2, is_ef1_goods u σ ∧ is_alpha_mms_goods (1 - ε) u σ := by
  obtain ⟨σ, hef1, hmms1⟩ := op_2424_partial_two_agents_one_mms m u hu
  exact ⟨σ, hef1, is_alpha_mms_goods_mono_alpha (by linarith) hmms hmms1⟩
