import AFTD.Prelude
import AFTD.Kb.Physics.CradleUnitB

/-!
# cradle_unit_dirichlet_sol

Topic: classical_mechanics   Node: 30a509b4db47

Provenance: helper lemma. step towards perfect_cradle_integer_mass_attained

The Dirichlet solution of the unit-gap cradle at spectral parameter j: the real sequence with x₀ = 0, x₁ = 1 and x_{r+2} = j·b_{r+1}·x_{r+1} − x_r for all r.
-/

/-- Dirichlet recurrence solution for the unit-gap cradle at spectral parameter j. -/
noncomputable def cradle_unit_dirichlet_sol (n j : ℕ) : ℕ → ℝ := fun r => (Nat.rec (0 : ℝ) (fun _ _ => 1) r) * 0 +
  (fun r : ℕ => match r with
    | 0 => (0 : ℝ)
    | 1 => (1 : ℝ)
    | r + 2 => (j : ℝ) * cradle_unit_b n (r + 1) * cradle_unit_dirichlet_sol n j (r + 1)
        - cradle_unit_dirichlet_sol n j r) r
