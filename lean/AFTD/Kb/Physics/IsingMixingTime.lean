import AFTD.Prelude
import AFTD.Kb.Physics.IsingEnergy
import AFTD.Kb.Physics.IsingGlauberGenerator
import AFTD.Kb.Physics.IsingGrid
import AFTD.Kb.Physics.IsingExteriorBoundary

/-!
# ising_mixing_time

Topic: statistical_mechanics   Node: 5c072ee35bb0

Provenance: formalization of a published result. Source: Levin-Peres-Wilmer (2009), arXiv:2611.31180

The total-variation mixing time to distance 1/4 of the continuous-time single-spin heat-bath Glauber dynamics on {x : ℤ × ℤ // x ∈ ising_grid n} → Bool with boundary condition tau : {y : ℤ × ℤ // y ∈ ising_exterior_boundary n} → Bool at inverse temperature beta : ℝ, defined as the infimum of non-negative times t such that the worst-case total variation distance between the transition distribution and the Gibbs measure is at most 1/4.
-/

/-- Total-variation mixing time to distance 1/4 of Glauber dynamics on Lambda_n with boundary tau. -/
noncomputable def ising_mixing_time {n : ℕ} (β : ℝ)
    (τ : {y : ℤ × ℤ // y ∈ ising_exterior_boundary n} → Bool) : ℝ :=
  let gibbs (σ : {x : ℤ × ℤ // x ∈ ising_grid n} → Bool) : ℝ :=
    let w (s : {x : ℤ × ℤ // x ∈ ising_grid n} → Bool) := Real.exp (β * ising_energy s τ)
    w σ / ∑ s : {x : ℤ × ℤ // x ∈ ising_grid n} → Bool, w s
  let tv (t : ℝ) (σ₀ : {x : ℤ × ℤ // x ∈ ising_grid n} → Bool) : ℝ :=
    let Pt : Matrix ({x : ℤ × ℤ // x ∈ ising_grid n} → Bool)
                    ({x : ℤ × ℤ // x ∈ ising_grid n} → Bool) ℝ :=
      NormedSpace.exp (t • ising_glauber_generator β τ)
    (1 / 2 : ℝ) * ∑ σ : {x : ℤ × ℤ // x ∈ ising_grid n} → Bool, |Pt σ₀ σ - gibbs σ|
  let worst_tv (t : ℝ) : ℝ :=
    sSup {d | ∃ σ₀ : {x : ℤ × ℤ // x ∈ ising_grid n} → Bool, d = tv t σ₀}
  sInf {t : ℝ | 0 ≤ t ∧ worst_tv t ≤ 1 / 4}
