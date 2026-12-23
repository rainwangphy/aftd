import AFTD.Prelude

/-!
# condorcet_rank_conditional_square

Topic: social_choice   Node: 8bb1f9978aeb

Provenance: helper lemma. OP-4157, IN-2610. Needed to bound the price after conditional replication of two shared inputs for condorcet_four_opposition_of_rank_calibration. See state/campaigns/condorcet_four_tools/direct_profiles.md and the dual estimate in experiments 75270 and 75273.

If x is a real nondecreasing sequence starting at zero and p is between zero and one, the square of the sum of increments of x weighted by p is at most the sum of increments of x squared weighted by p.
-/

theorem condorcet_rank_conditional_square (n : ℕ) (x p : ℕ → ℝ)
    (base : x 0 = 0) (mono : ∀ i < n, x i ≤ x (i+1))
    (prob : ∀ i < n, 0 ≤ p i ∧ p i ≤ 1) :
    (∑ i ∈ Finset.range n, (x (i+1) - x i)*p i)^2 ≤
      ∑ i ∈ Finset.range n, (x (i+1)^2 - x i^2)*p i := by
  let S : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, (x (i + 1) - x i) * p i
  let T : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, (x (i + 1) ^ 2 - x i ^ 2) * p i
  have main : ∀ k, k ≤ n → S k ≤ x k ∧ S k ^ 2 ≤ T k := by
    intro k
    induction k with
    | zero =>
        intro hk
        simp [S, T, base]
    | succ k ih =>
        intro hk
        have hklt : k < n := Nat.lt_of_succ_le hk
        have ihk : S k ≤ x k ∧ S k ^ 2 ≤ T k := ih (Nat.le_of_succ_le hk)
        have hm := mono k hklt
        have hp := prob k hklt
        have ha : 0 ≤ x (k + 1) - x k := sub_nonneg.mpr hm
        have hSstep : S (k + 1) = S k + (x (k + 1) - x k) * p k := by
          simp [S, Finset.sum_range_succ]
        have hTstep : T (k + 1) = T k + (x (k + 1) ^ 2 - x k ^ 2) * p k := by
          simp [T, Finset.sum_range_succ]
        constructor
        · rw [hSstep]
          have hterm : (x (k + 1) - x k) * p k ≤ x (k + 1) - x k := by
            calc (x (k + 1) - x k) * p k ≤ (x (k + 1) - x k) * 1 :=
              mul_le_mul_of_nonneg_left hp.2 ha
              _ = x (k + 1) - x k := by ring
          linarith
        · rw [hSstep, hTstep]
          have hcross : 2 * S k * ((x (k + 1) - x k) * p k) ≤
              2 * x k * ((x (k + 1) - x k) * p k) := by
            have hnonneg : 0 ≤ (x (k + 1) - x k) * p k := mul_nonneg ha hp.1
            have := mul_le_mul_of_nonneg_right ihk.1 hnonneg
            nlinarith
          have hp_sq : p k ^ 2 ≤ p k := by
            nlinarith [sq_nonneg (1 - p k), hp.1, hp.2]
          have hlast : ((x (k + 1) - x k) * p k) ^ 2 ≤
              (x (k + 1) - x k) ^ 2 * p k := by
            have ha2 : 0 ≤ (x (k + 1) - x k) ^ 2 := sq_nonneg _
            have := mul_le_mul_of_nonneg_left hp_sq ha2
            nlinarith
          have hxeq : x (k + 1) = x k + (x (k + 1) - x k) := by ring
          nlinarith [ihk.2]
  exact (main n le_rfl).2
