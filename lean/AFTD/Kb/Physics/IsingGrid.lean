import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ising_grid

Topic: statistical_mechanics   Node: fb7027d15b9e

Provenance: formalization of a published result. Source: arXiv:2611.31180

The finite square box Lambda_n = {1, ..., n}^2 in the two-dimensional integer lattice Z^2.
-/

/-- The square box Lambda_n = {1, ..., n}^2 in Z^2. -/
def ising_grid (n : ℕ) : Finset (ℤ × ℤ) := (Finset.Icc 1 (n : ℤ)) ×ˢ (Finset.Icc 1 (n : ℤ))
