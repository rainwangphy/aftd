import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergSevenOddHalf
import AFTD.Kb.Tcs.AlternatingTverbergPolynomialSite
import AFTD.Kb.Tcs.AlternatingTverbergSevenBlock11
import AFTD.Kb.Tcs.AlternatingTverbergNumber

/-!
# alternating_tverberg_seven_dim_ten

Topic: combinatorics   Node: b516b574c1ea

Provenance: original. Related work: OP-4489, arXiv:2612.40327, Question 1. Application of the four-packet construction in experiments 91364 and 91369.

In dimension ten with seven colors, each unit of tolerance adds exactly seven points to the alternating threshold.
-/

/-- In dimension ten with seven colors, each unit of tolerance adds exactly seven points to the alternating threshold. -/
theorem alternating_tverberg_seven_dim_ten (t : ℕ) :
    alternating_tverberg_number 10 7 t = alternating_tverberg_number 10 7 0 + 7*t := by
  apply alternating_tverberg_seven_odd_half 2 _ t
  exact alternating_tverberg_polynomial_site (d := 10) (by decide) (by decide)
    (by decide) alternating_tverberg_seven_block_11
