import AFTD.Prelude
import AFTD.Kb.Physics.IsingGrid
import AFTD.Kb.Physics.IsingNeighbors
import AFTD.Kb.Physics.IsingExteriorBoundary
import AFTD.Kb.Physics.IsingRingSpin

/-!
# ising_energy

Topic: statistical_mechanics   Node: de0ee943d915

Provenance: formalization of a published result. Source: arXiv:2611.31180

The positive interaction energy sum (without leading minus sign) of a configuration sigma : {x : ℤ × ℤ // x ∈ ising_grid n} → Bool and a boundary condition tau : {y : ℤ × ℤ // y ∈ ising_exterior_boundary n} → Bool, defined as the sum over x in ising_grid n of spin(sigma x) times the sum over y in ising_neighbors x of (1/2)*spin(sigma y) if y in ising_grid n else spin(tau y), where boolean true corresponds to spin +1 and false to -1.
-/

/-- The nearest-neighbour Ising interaction energy on Lambda_n with boundary condition tau. -/
noncomputable def ising_energy {n : ℕ} (σ : {x : ℤ × ℤ // x ∈ ising_grid n} → Bool)
    (τ : {y : ℤ × ℤ // y ∈ ising_exterior_boundary n} → Bool) : ℝ :=
  let spin (y : ℤ × ℤ) : ℝ :=
    if hy : y ∈ ising_grid n then ising_ring_spin (σ ⟨y, hy⟩)
    else if hy' : y ∈ ising_exterior_boundary n then ising_ring_spin (τ ⟨y, hy'⟩)
    else 0
  ∑ x : {x // x ∈ ising_grid n},
    ising_ring_spin (σ x) *
      (∑ y ∈ ising_neighbors x.1,
        if y ∈ ising_grid n then (1 / 2 : ℝ) * spin y else spin y)
