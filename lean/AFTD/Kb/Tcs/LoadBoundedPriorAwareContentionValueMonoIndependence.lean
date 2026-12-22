import AFTD.Prelude
import AFTD.Kb.Tcs.LoadBoundedPriorAwareContentionValue

/-!
# load_bounded_prior_aware_contention_value_mono_independence

Topic: online_algorithms   Node: d39f8c887bde

Provenance: original. Related work: knowledgebase

For all independence orders j₁ and j₂ with j₁ ≤ j₂, integer capacity k, and load bound μ, the load-bounded prior-aware contention value is monotone in the independence order: load_bounded_prior_aware_contention_value j₁ k μ ≤ load_bounded_prior_aware_contention_value j₂ k μ.
-/

/-- The load-bounded prior-aware contention value weakly increases with the independence order. -/
theorem load_bounded_prior_aware_contention_value_mono_independence
    (j₁ j₂ k : ℕ) (μ : ℝ) (h : j₁ ≤ j₂) :
    load_bounded_prior_aware_contention_value j₁ k μ ≤
      load_bounded_prior_aware_contention_value j₂ k μ := by
  open Finset in
  unfold load_bounded_prior_aware_contention_value
  apply csSup_le_csSup
  · exact ⟨1, fun c hc => hc.1.2⟩
  · refine ⟨0, ⟨le_refl 0, zero_le_one⟩, fun n hkn x hx hxmu P hP hPsum hJ => ?_⟩
    refine ⟨fun R S => if S = ∅ then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro R S; dsimp; split_ifs <;> linarith
    · intro R
      simp only [sum_ite_eq', mem_univ, ite_true]
    · intro R S hRS
      dsimp
      split_ifs with hS
      · subst hS
        exfalso
        apply hRS
        exact ⟨empty_subset R, by simp⟩
      · rfl
    · intro i hi
      simp only [MulZeroClass.zero_mul]
      apply sum_nonneg
      intro R _
      apply mul_nonneg (hP R)
      apply sum_nonneg
      intro S _
      split_ifs <;> linarith
  · intro c hc
    refine ⟨hc.1, fun n hkn x hx hxmu P hP hPsum hJ => ?_⟩
    apply hc.2 n hkn x hx hxmu P hP hPsum
    intro J hJcard
    apply hJ
    exact le_trans hJcard (max_le_max_left 1 h)
