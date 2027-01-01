import AFTD.Prelude

/-!
# two_block_ratio_five

Topic: combinatorics   Node: ab8608691dd3

Provenance: formalization of a published result. Source: arXiv:2612.51107 Section 2.1, proof of Theorem 2.1

For m = 5, the two-block ratio (1/2) * (1 + 1/(5-2))^{5-2} * ((5-1)^3 / (5^2 * (5-2))) * (1 - 1/(5-1)^5) equals 682/675.
-/

/-- At m=5 the two-block ratio of rainbow density to uniform benchmark equals 682/675. -/
theorem two_block_ratio_five :
  (1 / 2 : ℚ) * (1 + 1 / (5 - 2 : ℚ)) ^ (5 - 2) *
    ((5 - 1 : ℚ) ^ 3 / ((5 : ℚ) ^ 2 * (5 - 2 : ℚ))) *
    (1 - 1 / ((5 - 1 : ℚ) ^ 5)) = 682 / 675 := by first | (simp_all; done) | omega | decide | linarith | positivity | (aesop; done)
