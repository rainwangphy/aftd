import AFTD.Prelude

/-!
# nim_nonpet_parameter_differences

Topic: combinatorial_games   Node: 9a8f2537ed32

Provenance: helper lemma. arXiv:2612.25516 Corollary 7.1, arithmetic in (19), step for Corollary 7.1

For 1 ≤ k ≤ n subtracting each pet parameter condition of Table 2 from its domestic condition gives, in order, n = 2k or k = 1 with n > 2, k < n, the empty range, and k ≥ 2 with n = k+1 or n = k.
-/

theorem nim_nonpet_parameter_differences (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (((n ≤ 2*k ∨ k = 1) ∧ ¬ n < 2*k) ↔ (n = 2*k ∨ (k = 1 ∧ 2 < n))) ∧
    ((True ∧ ¬ k = n) ↔ k < n) ∧
    (((k = 1 ∨ k = n) ∧ ¬ (k = 1 ∨ k = n)) ↔ False) ∧
    (((k = 1 ∨ n ≤ k+1) ∧ ¬ k = 1) ↔ (2 ≤ k ∧ (n = k+1 ∨ n = k))) := by
  simp only [true_and, and_not_self, iff_self, true_and]
  omega
