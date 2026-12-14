import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindContentionGuarantee
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.PriorAwareUniformContentionValue
import AFTD.Kb.Tcs.PriorBlindContentionZeroGuarantee

/-!
# prior_blind_le_prior_aware_uniform_contention_value

Topic: online_algorithms   Node: 561d45dd7818

Provenance: helper lemma. knowledgebase, OP-3549

For every integer independence order t and every capacity k, the prior-blind uniform contention value B_t(k) is at most the prior-aware uniform contention value A_t(k).
-/

/-- For every independence order t and capacity k, the prior-blind uniform contention value is at most the prior-aware uniform contention value. -/
theorem prior_blind_le_prior_aware_uniform_contention_value (t k : ℕ) :
    prior_blind_uniform_contention_value t k ≤ prior_aware_uniform_contention_value t k := by
  unfold prior_blind_uniform_contention_value prior_aware_uniform_contention_value
  apply csSup_le_csSup
  · -- the prior-aware feasible set is bounded above by 1
    exact ⟨1, fun c hc => hc.1.2⟩
  · -- 0 always lies in the prior-blind feasible set
    exact ⟨0, ⟨⟨le_refl 0, zero_le_one⟩, prior_blind_contention_zero_guarantee t k⟩⟩
  · -- the prior-blind guarantee is stronger: its selector is chosen before the law
    intro c hc
    refine ⟨hc.1, ?_⟩
    intro n hn x hx hsum μ hμ0 hμ1 hμJ
    obtain ⟨σ, hσ0, hσ1, hσsupp, hσ⟩ := hc.2 n hn x hx hsum
    exact ⟨σ, hσ0, hσ1, hσsupp, fun i hi => hσ μ hμ0 hμ1 hμJ i hi⟩
