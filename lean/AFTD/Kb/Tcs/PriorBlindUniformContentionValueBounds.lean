import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.PriorBlindContentionZeroGuarantee
import AFTD.Kb.Tcs.PriorBlindContentionGuarantee

/-!
# prior_blind_uniform_contention_value_bounds

Topic: online_algorithms   Node: 1a32fa41c935

Provenance: helper lemma. OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

The correctly normalized universal selector guarantee lies in the unit interval.
-/

open Finset Filter

theorem prior_blind_uniform_contention_value_bounds (t k : ℕ) :
    prior_blind_uniform_contention_value t k ∈ Set.Icc 0 1 := by
  let A := {c : ℝ | c ∈ Set.Icc 0 1 ∧ prior_blind_contention_guarantee t k c}
  have hz : (0:ℝ) ∈ A := ⟨⟨le_rfl,zero_le_one⟩,prior_blind_contention_zero_guarantee t k⟩
  have hu : ∀ c ∈ A, c ≤ 1 := fun c hc => hc.1.2
  exact ⟨le_csSup ⟨1,hu⟩ hz, csSup_le ⟨0,hz⟩ hu⟩
