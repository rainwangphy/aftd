import AFTD.Prelude

/-!
# cycle_power_dyadic_rank_of_le_two_pow

Topic: combinatorics   Node: 4a70c85d550e

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-03); no claim about the open problem itself.

Every natural number n with 2 ≤ n ≤ 2^j lies in a dyadic interval: there is i with 1 ≤ i ≤ j and 2^(i-1) < n ≤ 2^i.
-/

theorem cycle_power_dyadic_rank_of_le_two_pow (j : ℕ) : ∀ n : ℕ, 2 ≤ n → n ≤ 2^j → ∃ i, 1 ≤ i ∧ i ≤ j ∧ 2^(i-1) < n ∧ n ≤ 2^i := by
  induction j with
  | zero => intro n h1 h2; simp at h2; omega
  | succ j ih =>
    intro n h1 h2
    by_cases h : n ≤ 2^j
    · obtain ⟨i, a, b, c, d⟩ := ih n h1 h
      exact ⟨i, a, by omega, c, d⟩
    · exact ⟨j+1, by omega, le_refl _, by simpa using (not_le.mp h), h2⟩
