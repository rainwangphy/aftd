import AFTD.Prelude

/-!
# three_row_support_polynomial_bound

Topic: combinatorics   Node: 4f1d3f8a6add

Provenance: helper lemma. Support-polynomial certificate for arXiv:2612.00371v1, Conjecture 8.2.

For nonnegative universal, pair and singleton support masses with each of three row sums equal to one, the minimal-cover polynomial is at least 29/48.
-/

theorem three_row_support_polynomial_bound
    (a b c t x y z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hr1 : x + b + c + t = 1)
    (hr2 : y + a + c + t = 1)
    (hr3 : z + a + b + t = 1) :
    (29 : ℝ) / 48 ≤ t + a*x + b*y + c*z + a*b + a*c + b*c + x*y*z := by
  let A := a+b+c
  let q := A/3
  let B := 1-t-2*A/3
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B, A]; linarith
  have hsq : 0 ≤ (a-q)^2 + (b-q)^2 + (c-q)^2 := by positivity
  have h1 : 0 ≤ (t/2 + 2*A/9) * ((a-q)^2 + (b-q)^2 + (c-q)^2) := by positivity
  have h2 : 0 ≤ (1/3:ℝ) * (a*(a-q)^2 + b*(b-q)^2 + c*(c-q)^2) := by positivity
  have h3 : 0 ≤ 3*(q-(1/3-B/2))^2 := by positivity
  have h4 : 0 ≤ (B-1/2)^2*(B+1/4) := by positivity
  have hex : x = 1-t-b-c := by linarith
  have hey : y = 1-t-a-c := by linarith
  have hez : z = 1-t-a-b := by linarith
  have hid : t + a*x + b*y + c*z + a*b + a*c + b*c + x*y*z - (29:ℝ)/48 =
      (t/2 + 2*A/9) * ((a-q)^2 + (b-q)^2 + (c-q)^2) +
      (1/3:ℝ) * (a*(a-q)^2 + b*(b-q)^2 + c*(c-q)^2) +
      3*(q-(1/3-B/2))^2 + (B-1/2)^2*(B+1/4) := by
    rw [hex,hey,hez]
    dsimp [A,q,B]
    ring
  linarith
