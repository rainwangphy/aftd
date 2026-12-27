import AFTD.Prelude
import AFTD.Kb.Physics.IsingGrid
import AFTD.Kb.Physics.IsingNeighbors
import AFTD.Kb.Physics.IsingExteriorBoundary
import AFTD.Kb.Physics.IsingRingSpin

/-!
# ising_glauber_generator

Topic: statistical_mechanics   Node: 412f1c0b2b80

Provenance: formalization of a published result. Source: Glauber (1963), arXiv:2611.31180

The infinitesimal generator matrix of continuous-time single-spin heat-bath Glauber dynamics on {-1, +1}^(Lambda_n) with boundary condition tau at inverse temperature beta, where each site updates at Poisson rate 1.
-/

/-- Infinitesimal generator matrix of continuous-time heat-bath Glauber dynamics on Lambda_n. -/
noncomputable def ising_glauber_generator {n : ℕ} (β : ℝ)
    (τ : {y : ℤ × ℤ // y ∈ ising_exterior_boundary n} → Bool) :
    Matrix ({x : ℤ × ℤ // x ∈ ising_grid n} → Bool)
           ({x : ℤ × ℤ // x ∈ ising_grid n} → Bool) ℝ :=
  let spin (σ : {x : ℤ × ℤ // x ∈ ising_grid n} → Bool) (y : ℤ × ℤ) : ℝ :=
    if hy : y ∈ ising_grid n then ising_ring_spin (σ ⟨y, hy⟩)
    else if hy' : y ∈ ising_exterior_boundary n then ising_ring_spin (τ ⟨y, hy'⟩)
    else 0
  let field (σ : {x : ℤ × ℤ // x ∈ ising_grid n} → Bool) (x : ℤ × ℤ) : ℝ :=
    ∑ y ∈ ising_neighbors x, spin σ y
  let flip_rate (σ : {x : ℤ × ℤ // x ∈ ising_grid n} → Bool) (x : {x // x ∈ ising_grid n}) : ℝ :=
    1 / (1 + Real.exp (2 * β * ising_ring_spin (σ x) * field σ x.1))
  let flip (σ : {x : ℤ × ℤ // x ∈ ising_grid n} → Bool) (x : {x // x ∈ ising_grid n}) :
      {x // x ∈ ising_grid n} → Bool :=
    fun y => if y = x then !σ x else σ y
  fun σ σ' =>
    if σ = σ' then - ∑ x : {x // x ∈ ising_grid n}, flip_rate σ x
    else ∑ x : {x // x ∈ ising_grid n}, if σ' = flip σ x then flip_rate σ x else 0
