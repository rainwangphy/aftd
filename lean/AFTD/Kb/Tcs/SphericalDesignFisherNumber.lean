import AFTD.Prelude

/-!
# spherical_design_fisher_number

Topic: combinatorics   Node: b5e899925e00

Provenance: formalization of a published result. Source: Tirasan Khandhawit, Constant distance potentials, cross-polytopes and tight spherical 5-designs, arXiv:2612.17520, Conjecture 4.3. The spherical design condition is given by the unit-sphere directional moments through degree p.

For natural d,p put m equal to p divided by 2 rounded down. If p is even return binomial(d+m−1,m)+binomial(d+m−2,m−1), and if p is odd return twice binomial(d+m−1,m), with natural number subtraction throughout.
-/

def spherical_design_fisher_number (d p : ℕ) : ℕ :=
  let m := p / 2
  if Even p then Nat.choose (d+m-1) m + Nat.choose (d+m-2) (m-1)
  else 2 * Nat.choose (d+m-1) m
