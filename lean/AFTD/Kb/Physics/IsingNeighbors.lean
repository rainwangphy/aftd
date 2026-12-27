import AFTD.Prelude

/-!
# ising_neighbors

Topic: statistical_mechanics   Node: 39107ee833c8

Provenance: formalization of a published result. Source: folklore

The set of four nearest neighbours of a site x in the two-dimensional square lattice Z^2.
-/

/-- The four nearest neighbours of a site in the square lattice Z^2. -/
def ising_neighbors (x : ℤ × ℤ) : Finset (ℤ × ℤ) := {(x.1 + 1, x.2), (x.1 - 1, x.2), (x.1, x.2 + 1), (x.1, x.2 - 1)}
