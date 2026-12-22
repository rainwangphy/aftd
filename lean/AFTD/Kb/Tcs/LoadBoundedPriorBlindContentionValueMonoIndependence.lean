import AFTD.Prelude
import AFTD.Kb.Tcs.LoadBoundedPriorBlindContentionValue
import AFTD.Kb.Tcs.C

/-!
# load_bounded_prior_blind_contention_value_mono_independence

Topic: online_algorithms   Node: 46e61f633e85

Provenance: original. Related work: knowledgebase

For all independence orders j₁ and j₂ with j₁ ≤ j₂, integer capacity k, and load bound μ, the load-bounded prior-blind uniform contention value is monotone in the independence order: load_bounded_prior_blind_contention_value j₁ k μ ≤ load_bounded_prior_blind_contention_value j₂ k μ.
-/

lemma load_bounded_prior_blind_contention_value_mono_independence_sSup_mono_of_nonneg
    {s t : Set ℝ} (h_sub : s ⊆ t) (hb : BddAbove t) (ht_nonneg : ∀ c ∈ t, 0 ≤ c) :
    sSup s ≤ sSup t := by
  by_cases hs : s.Nonempty
  · exact csSup_le_csSup hb hs h_sub
  · rw [Set.not_nonempty_iff_eq_empty] at hs
    rw [hs, Real.sSup_empty]
    by_cases ht : t.Nonempty
    · rcases ht with ⟨c, hc⟩
      have hc0 := ht_nonneg c hc
      have hcle := le_csSup hb hc
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at ht
      rw [ht, Real.sSup_empty]

/-- The load-bounded prior-blind uniform contention value weakly increases with the independence order. -/
theorem load_bounded_prior_blind_contention_value_mono_independence
    (j₁ j₂ k : ℕ) (μ : ℝ) (h : j₁ ≤ j₂) :
    load_bounded_prior_blind_contention_value j₁ k μ ≤
      load_bounded_prior_blind_contention_value j₂ k μ := by
  unfold load_bounded_prior_blind_contention_value
  apply load_bounded_prior_blind_contention_value_mono_independence_sSup_mono_of_nonneg
  · intro c hc
    dsimp at hc ⊢
    refine ⟨hc.1, fun n hkn x hx hmu => ?_⟩
    obtain ⟨σ, hσ0, hσ1, hσk, hσP⟩ := hc.2 n hkn x hx hmu
    refine ⟨σ, hσ0, hσ1, hσk, fun P hP0 hP1 hPJ i hxi => ?_⟩
    apply hσP P hP0 hP1 (fun J hJ => hPJ J (le_trans hJ (max_le_max_left 1 h))) i hxi
  · exact ⟨1, fun c hc => hc.1.2⟩
  · intro c hc
    exact hc.1.1
