import AFTD.Prelude
import AFTD.Kb.Physics.IsingGrid
import AFTD.Kb.Physics.IsingNeighbors

/-!
# ising_exterior_boundary

Topic: statistical_mechanics   Node: 19160118c915

Provenance: formalization of a published result. Source: arXiv:2611.31180

The exterior boundary of the box Lambda_n in Z^2, consisting of all sites outside Lambda_n that have at least one neighbour in Lambda_n.
-/

/-- The exterior boundary of the box Lambda_n in Z^2. -/
def ising_exterior_boundary (n : ℕ) : Finset (ℤ × ℤ) := ((ising_grid n).biUnion ising_neighbors).filter (fun y => y ∉ ising_grid n)
