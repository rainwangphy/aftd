import AFTD.Prelude

/-!
# power_distance_fisher_number

Topic: combinatorics   Node: 7ca70596a521

Provenance: formalization of a published result. Source: Tirasan Khandhawit, Constant distance potentials, cross-polytopes and tight spherical 5-designs, arXiv:2612.17520, Conjecture 4.3 and Sections 1.2 and 4.4. The spherical design condition is written as rotation invariance of each directional moment, equivalently exact polynomial averages by polarization and averaging over the sphere. https://arxiv.org/pdf/2612.17520

For natural d,p put m=floor(p/2). Return the natural number choose(d+m−1,m)+choose(d+m−2,m−1) when p is even, and 2 choose(d+m−1,m) when p is odd. Subtractions are natural number subtractions truncated at zero.
-/

def power_distance_fisher_number (d p : ℕ) : ℕ :=
  let m := p / 2
  if Even p then (d + m - 1).choose m + (d + m - 2).choose (m - 1)
  else 2 * (d + m - 1).choose m
