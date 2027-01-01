import AFTD.Prelude

/-!
# bell_proj

Topic: quantum   Node: e412f2b70cf1

Provenance: formalization of a published result. Source: arXiv:2612.48981 Sec II.1

The canonical maximally entangled Bell state projector |Φ_d⟩⟨Φ_d| on C^d ⊗ C^d.
-/

/-- The Bell state projector on A₁ C of local dimension d. -/
noncomputable def bell_proj (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := fun ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ => if a₁ = c₁ ∧ a₂ = c₂ then (1 : ℂ) / d else 0
