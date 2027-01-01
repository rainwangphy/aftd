import AFTD.Prelude

/-!
# port_proj_2

Topic: quantum   Node: 12f67b4dabf2

Provenance: formalization of a published result. Source: arXiv:2612.48981 Eq 17

The projector Π₂ = |Φ_d⟩⟨Φ_d|_{A₂ C} ⊗ 𝕀_{A₁} on C^d ⊗ C^d ⊗ C^d.
-/

/-- The port projector Π₂ = |Φ_d⟩⟨Φ_d|_{A₂ C} ⊗ 𝕀_{A₁} on A₁ A₂ C. -/
noncomputable def port_proj_2 (d : ℕ) :
    Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ := fun ⟨a₁, a₂, c⟩ ⟨a'₁, a'₂, c'⟩ =>
    (if a₂ = c ∧ a'₂ = c' then (1 : ℂ) / d else 0) * (if a₁ = a'₁ then 1 else 0)
