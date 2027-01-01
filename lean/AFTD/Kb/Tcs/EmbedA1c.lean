import AFTD.Prelude

/-!
# embed_a1c

Topic: quantum   Node: 8a53106c70b3

Provenance: formalization of a published result. Source: arXiv:2612.48981 Eq 17

Embedding an operator on C^d ⊗ C^d (acting on A₁ C) into C^d ⊗ C^d ⊗ C^d (acting on A₁ A₂ C) by tensoring with identity on A₂.
-/

/-- Embedding an operator on A₁ C into A₁ A₂ C by tensoring with the identity on A₂. -/
def embed_a1c (d : ℕ) (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ := fun ⟨a₁, a₂, c⟩ ⟨a'₁, a'₂, c'⟩ =>
    M ⟨a₁, c⟩ ⟨a'₁, c'⟩ * (if a₂ = a'₂ then 1 else 0)
