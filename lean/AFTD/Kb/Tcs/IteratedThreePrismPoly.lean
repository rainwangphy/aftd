import AFTD.Prelude

/-!
# iterated_three_prism_poly

Topic: combinatorics   Node: e327f501e5d3

Provenance: formalization of a published result. Source: arXiv:2612.06072, Lemma 3.2

The iterated 3-prism normalized genus polynomial sequence P_n in ℝ[x], defined by initial values P_0 = 4/27, P_1 = 1 + 19x + 12x^2, P_2 = 1 + 175x + 2560x^2 + 4176x^3 and recurrence P_{n+3} = (1 + 144x)P_{n+2} + 54x(2 - 29x + 306x^2)P_{n+1} - 5832x^3(1 - 11x)P_n for n ≥ 0.
-/

/-- Iterated 3-prism normalized genus polynomial sequence P_n. -/
noncomputable def iterated_three_prism_poly : ℕ → Polynomial ℝ
| 0 => Polynomial.C (4 / 27 : ℝ)
| 1 => 1 + 19 * Polynomial.X + 12 * Polynomial.X ^ 2
| 2 => 1 + 175 * Polynomial.X + 2560 * Polynomial.X ^ 2 + 4176 * Polynomial.X ^ 3
| n + 3 =>
  (1 + 144 * Polynomial.X) * iterated_three_prism_poly (n + 2) +
  54 * Polynomial.X * (2 - 29 * Polynomial.X + 306 * Polynomial.X ^ 2) * iterated_three_prism_poly (n + 1) -
  5832 * Polynomial.X ^ 3 * (1 - 11 * Polynomial.X) * iterated_three_prism_poly n
