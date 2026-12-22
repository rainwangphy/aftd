import AFTD.Prelude
import AFTD.Kb.Tcs.LoadBoundedPriorBlindContentionValue
import AFTD.Kb.Tcs.LoadBoundedPriorAwareContentionValue

/-!
# load_bounded_prior_blind_le_prior_aware_contention_value

Topic: online_algorithms   Node: dcbba2118364

Provenance: original. Related work: knowledgebase

For every independence order j, integer capacity k, and load bound μ, the load-bounded prior-blind uniform contention value is at most the load-bounded prior-aware contention value: load_bounded_prior_blind_contention_value j k μ ≤ load_bounded_prior_aware_contention_value j k μ.
-/

/-- The load-bounded prior-blind uniform contention value is at most the prior-aware contention value. -/
theorem load_bounded_prior_blind_le_prior_aware_contention_value (j k : ℕ) (μ : ℝ) :
    load_bounded_prior_blind_contention_value j k μ ≤
      load_bounded_prior_aware_contention_value j k μ := by
  unfold load_bounded_prior_blind_contention_value load_bounded_prior_aware_contention_value
  apply csSup_le_csSup
  · exact ⟨1, fun c hc => hc.1.2⟩
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    intro n hn x hx hsum
    classical
    refine ⟨fun _ S => if S = ∅ then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro R S; dsimp only; split_ifs <;> norm_num
    · intro R; simp
    · intro R S h
      apply if_neg
      intro he; subst S; exact h ⟨Finset.empty_subset _, by simp⟩
    · intro P hP0 hP1 hPJ i hi
      rw [zero_mul]
      exact Finset.sum_nonneg (fun R _ => mul_nonneg (hP0 R) (Finset.sum_nonneg (fun S _ => by dsimp only; split_ifs <;> norm_num)))
  · intro c hc
    refine ⟨hc.1, ?_⟩
    intro n hn x hx hsum P hP0 hP1 hPJ
    obtain ⟨σ, hσ0, hσ1, hσsupp, hσ⟩ := hc.2 n hn x hx hsum
    exact ⟨σ, hσ0, hσ1, hσsupp, fun i hi => hσ P hP0 hP1 hPJ i hi⟩
