import AFTD.Prelude
import AFTD.Kb.Tcs.OddCoveringDelta
import AFTD.Kb.Tcs.BallIntersectionWeight

/-!
# is_ball_intersection_two_coloring

Topic: information   Node: 3def437e1d16

Provenance: formalization of a published result. Source: arXiv:2612.49172 Thm. 10

For natural numbers q, n, mu, a subset C of (Fin n → Fin q) and its complement P = univ \ C satisfy is_ball_intersection_two_coloring q n mu C if C and P are nonempty, every x in C has sum over y in C of ball_intersection_weight q n x y equal to (L*(mu - 1) + delta^2 + 1)/2 and sum over y in P equal to (L*(L - mu) - delta^2 - 1)/2, and every x in P has sum over y in C equal to (mu*L + 1)/2 and sum over y in P equal to (L*(L - mu - 1) - 1)/2, where L = 1 + n*(q-1) and delta = odd_covering_delta q n.
-/

/-- Equitable 2-partition of the ball-intersection multigraph attaining the quotient matrix Q_Delta. -/
def is_ball_intersection_two_coloring (q n μ : ℕ) (C : Finset (Fin n → Fin q)) : Prop :=
  let L := 1 + n * (q - 1)
  let δ := odd_covering_delta q n
  let P := Finset.univ \ C
  let q11 := (L * (μ - 1) + δ ^ 2 + 1) / 2
  let q12 := (L * (L - μ) - δ ^ 2 - 1) / 2
  let q21 := (μ * L + 1) / 2
  let q22 := (L * (L - μ - 1) - 1) / 2
  C.Nonempty ∧ P.Nonempty ∧
  (∀ x ∈ C, ∑ y ∈ C, ball_intersection_weight q n x y = q11 ∧
            ∑ y ∈ P, ball_intersection_weight q n x y = q12) ∧
  (∀ x ∈ P, ∑ y ∈ C, ball_intersection_weight q n x y = q21 ∧
            ∑ y ∈ P, ball_intersection_weight q n x y = q22)
