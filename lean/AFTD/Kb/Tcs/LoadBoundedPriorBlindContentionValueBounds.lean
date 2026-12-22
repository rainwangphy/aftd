import AFTD.Prelude
import AFTD.Kb.Tcs.LoadBoundedPriorBlindContentionValue

/-!
# load_bounded_prior_blind_contention_value_bounds

Topic: online_algorithms   Node: b283c864893c

Provenance: original. Related work: knowledgebase

For every independence order j, integer capacity k, and load bound μ, the load-bounded prior-blind uniform contention value load_bounded_prior_blind_contention_value j k μ belongs to the unit interval [0, 1].
-/

/-- The load-bounded prior-blind uniform contention value lies in [0, 1]. -/
theorem load_bounded_prior_blind_contention_value_bounds (j k : ℕ) (μ : ℝ) :
    load_bounded_prior_blind_contention_value j k μ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold load_bounded_prior_blind_contention_value
  set S := {c |
      c ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ (n : ℕ),
          k ≤ n →
            ∀ (x : Fin n → ℝ),
              (∀ (i : Fin n), x i ∈ Set.Icc 0 1) →
                ∑ i, x i ≤ μ →
                  ∃ (σ : Finset (Fin n) → Finset (Fin n) → ℝ),
                    (∀ (R S : Finset (Fin n)), 0 ≤ σ R S) ∧
                      (∀ (R : Finset (Fin n)), ∑ S, σ R S = 1) ∧
                        (∀ (R S : Finset (Fin n)), ¬(S ⊆ R ∧ S.card ≤ k) → σ R S = 0) ∧
                          ∀ (P : Finset (Fin n) → ℝ),
                            (∀ (R : Finset (Fin n)), 0 ≤ P R) →
                              ∑ R, P R = 1 →
                                (∀ (J : Finset (Fin n)), J.card ≤ max 1 j → ∑ R with J ⊆ R, P R = ∏ i ∈ J, x i) →
                                  ∀ (i : Fin n), 0 < x i → c * x i ≤ ∑ R, P R * ∑ S with i ∈ S, σ R S}
  have hS_bdd : BddAbove S := ⟨1, fun _ hc => hc.1.2⟩
  have h0_in_S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩
    intro n _ x _ _
    refine ⟨fun _ S => if S = ∅ then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intros R S
      dsimp
      split_ifs <;> norm_num
    · intro R
      dsimp
      rw [Finset.sum_ite_eq']
      simp
    · intros R S hRS
      dsimp
      split_ifs with hS
      · subst hS
        exfalso
        apply hRS
        exact ⟨Finset.empty_subset R, by simp⟩
      · rfl
    · intros P hP _ _ i _
      rw [zero_mul]
      apply Finset.sum_nonneg
      intro R _
      apply mul_nonneg (hP R)
      apply Finset.sum_nonneg
      intro S _
      dsimp
      split_ifs <;> norm_num
  have hS_nonempty : S.Nonempty := ⟨0, h0_in_S⟩
  exact ⟨le_csSup hS_bdd h0_in_S, csSup_le hS_nonempty (fun _ hc => hc.1.2)⟩
