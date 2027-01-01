import AFTD.Prelude

/-!
# port_proj_1

Topic: quantum   Node: e6e7b2cf766c

Provenance: formalization of a published result. Source: arXiv:2612.48981 Eq 17

The projector Π₁ = |Φ_d⟩⟨Φ_d|_{A₁ C} ⊗ 𝕀_{A₂} on C^d ⊗ C^d ⊗ C^d.
-/

/-- The port projector Π₁ = |Φ_d⟩⟨Φ_d|_{A₁ C} ⊗ 𝕀_{A₂} on A₁ A₂ C. -/
noncomputable def port_proj_1 (d : ℕ) :
    Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ := fun ⟨a₁, a₂, c⟩ ⟨a'₁, a'₂, c'⟩ =>
    (if a₁ = c ∧ a'₁ = c' then (1 : ℂ) / d else 0) * (if a₂ = a'₂ then 1 else 0)
