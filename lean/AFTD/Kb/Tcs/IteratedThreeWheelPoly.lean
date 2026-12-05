import AFTD.Prelude

/-!
# iterated_three_wheel_poly

Topic: combinatorics   Node: daa178dd044f

Provenance: formalization of a published result. Source: arXiv:2612.06072, Eq. (1)

The iterated 3-wheel normalized genus polynomial sequence $W_n$ in $\mathbb{R}[x]$, defined by initial conditions $W_0 = 1/27$, $W_1 = 1 + 7x$, $W_2 = 1 + 139x + 1120x^2 + 468x^3$ and third-order linear recurrence $W_{n+3} = (1 + 144x)W_{n+2} + 54x(2 - 29x + 306x^2)W_{n+1} - 5832x^3(1 - 11x)W_n$ for $n \ge 0$.
-/

/-- The iterated 3-wheel normalized genus polynomials W_n defined by a third-order recurrence. -/
noncomputable def iterated_three_wheel_poly : ℕ → Polynomial ℝ
| 0 => Polynomial.C (1 / 27 : ℝ)
| 1 => 1 + 7 * Polynomial.X
| 2 => 1 + 139 * Polynomial.X + 1120 * Polynomial.X ^ 2 + 468 * Polynomial.X ^ 3
| n + 3 =>
  (1 + 144 * Polynomial.X) * iterated_three_wheel_poly (n + 2) +
  54 * Polynomial.X * (2 - 29 * Polynomial.X + 306 * Polynomial.X ^ 2) * iterated_three_wheel_poly (n + 1) -
  5832 * Polynomial.X ^ 3 * (1 - 11 * Polynomial.X) * iterated_three_wheel_poly n
