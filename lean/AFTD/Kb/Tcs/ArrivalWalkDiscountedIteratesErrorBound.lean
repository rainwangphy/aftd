import AFTD.Prelude

/-!
# arrival_walk_discounted_iterates_error_bound

Topic: algorithms   Node: e7cfa5d59fc2

Provenance: helper lemma. arXiv:2611.33785, Lemma 2.2 proof

For any real discount factor q with 0 ≤ q ≤ 1 and sequence E : ℕ → ℝ satisfying E 0 = 0 and E (k + 1) ≤ q * E k + (1 - q) * k for all k, the bound E k ≤ (1 - q) * (k * (k - 1) / 2) holds for all k : ℕ.
-/

/-- Error bound E_k <= (1-q) * k * (k-1) / 2 for iterates satisfying E_{k+1} <= q*E_k + (1-q)*k with E_0 = 0. -/
theorem arrival_walk_discounted_iterates_error_bound
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (E : ℕ → ℝ)
    (hE0 : E 0 = 0)
    (hErec : ∀ k, E (k + 1) ≤ q * E k + (1 - q) * (k : ℝ)) (k : ℕ) :
    E k ≤ (1 - q) * ((k : ℝ) * ((k : ℝ) - 1) / 2) := by
  have _ := hq1
  induction' k with k ih
  · simp [hE0]
  · push_cast
    have h1 : E (k + 1) ≤ q * E k + (1 - q) * (k : ℝ) := hErec k
    have h2 : q * E k ≤ q * ((1 - q) * ((k : ℝ) * ((k : ℝ) - 1) / 2)) :=
      mul_le_mul_of_nonneg_left ih hq0
    have hk : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      rcases k with _ | k'
      · simp
      · push_cast
        have : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
        nlinarith
    have hdiff : (1 - q) * (((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / 2) -
        (q * ((1 - q) * ((k : ℝ) * ((k : ℝ) - 1) / 2)) + (1 - q) * (k : ℝ)) =
        (1 - q) ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) / 2) := by ring
    have hsq : 0 ≤ (1 - q) ^ 2 := sq_nonneg (1 - q)
    have hpos : 0 ≤ (1 - q) ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) / 2) :=
      mul_nonneg hsq hk
    have h3 : q * ((1 - q) * ((k : ℝ) * ((k : ℝ) - 1) / 2)) + (1 - q) * (k : ℝ) ≤
        (1 - q) * (((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / 2) := by
      linarith
    linarith
