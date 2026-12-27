import AFTD.Prelude

/-!
# ising_beta_c

Topic: statistical_mechanics   Node: 3996653819f3

Provenance: formalization of a published result. Source: Kramers-Wannier (1941), Onsager (1944)

The real number defined by (1 / 2) * Real.log (1 + Real.sqrt 2), representing the critical inverse temperature beta_c of the two-dimensional nearest-neighbour Ising model on Z^2.
-/

/-- The critical inverse temperature constant of the 2D Ising model on Z^2. -/
noncomputable def ising_beta_c : ℝ := (1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2)
