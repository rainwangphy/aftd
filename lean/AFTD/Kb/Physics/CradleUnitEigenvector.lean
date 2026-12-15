import AFTD.Prelude
import AFTD.Kb.Physics.CradleUnitB

/-!
# cradle_unit_eigenvector

Topic: classical_mechanics   Node: 6ad3becf776d

Provenance: helper lemma. step towards perfect_cradle_integer_mass_attained

The Dirichlet solution x at v = j for the unit-gap cradle: x₀ = 0, x₁ = 1 and x_{r+2} = j·b_{r+1}·x_{r+1} − x_r.
-/

/-- Dirichlet recurrence solution for the unit-gap cradle at spectral parameter j. -/
noncomputable def cradle_unit_eigenvector (n j : ℕ) : ℕ → ℝ := fun r => (Nat.rec 1 (fun r xr1 => (j : ℝ) * cradle_unit_b n r * xr1
      - (Nat.rec 1 (fun _ _ => 1) 0 r)) 0 : ℝ) * 0
  + (fun r : ℕ => match r with
      | 0 => (0 : ℝ)
      | 1 => 1
      | r + 2 => (j : ℝ) * cradle_unit_b n (r + 1) * cradle_unit_eigenvector n j (r + 1)
          - cradle_unit_eigenvector n j r) r
