import AFTD.Prelude

/-!
# discrete_intermediate_value_stepping

Topic: fair_division   Node: 900b4267500a

Provenance: helper lemma. arXiv:2612.46071 Appendix 0.A

If a real sequence x on indices 0 through N has consecutive step differences of absolute value at most b with 0 ≤ b, starts at x 0 ≥ H, and ends at x N ≤ L, where H - L = b, then there exists an index t ≤ N such that L ≤ x t and x t ≤ H.
-/

/-- Discrete intermediate value property for a real sequence with steps at most b crossing an interval [L, H] of width b. -/
lemma discrete_intermediate_value_stepping
    {N : ℕ} (x : ℕ → ℝ) (b L H : ℝ) (hb : 0 ≤ b) (hHL : H - L = b)
    (hstep : ∀ t < N, |x (t + 1) - x t| ≤ b)
    (hstart : H ≤ x 0) (hend : x N ≤ L) :
    ∃ t ≤ N, L ≤ x t ∧ x t ≤ H := by
  have hLH : L ≤ H := by linarith
  have hxN : x N ≤ H := le_trans hend hLH
  have h_ex : ∃ n, x n ≤ H := ⟨N, hxN⟩
  classical
  let t := Nat.find h_ex
  have htN : t ≤ N := Nat.find_le hxN
  have htH : x t ≤ H := Nat.find_spec h_ex
  refine ⟨t, htN, ?_, htH⟩
  by_cases ht0 : t = 0
  · rw [ht0]
    linarith
  · obtain ⟨k, hk⟩ : ∃ k, t = k + 1 := Nat.exists_eq_succ_of_ne_zero ht0
    have hk_lt : k < t := by omega
    have hnot : ¬ (x k ≤ H) := Nat.find_min h_ex hk_lt
    have hgt : H < x k := not_le.mp hnot
    have hkN : k < N := by omega
    have hstep_k := hstep k hkN
    have hle : x k - x (k + 1) ≤ |x (k + 1) - x k| := by
      rw [abs_sub_comm]
      exact le_abs_self (x k - x (k + 1))
    rw [hk]
    linarith
