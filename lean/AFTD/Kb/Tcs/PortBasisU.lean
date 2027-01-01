import AFTD.Prelude

/-!
# port_basis_u

Topic: quantum   Node: 281d53554720

Provenance: formalization of a published result. Source: arXiv:2612.48981, Lemma 2 proof

The basis vector |u_x⟩ on A_1 A_2 C obtained by tensoring the Bell state on A_1 C with the computational basis state |x⟩ on A_2.
-/

/-- The computational basis vector |u_x⟩ = |Φ_d⟩_{A_1 C} |x⟩_{A_2}. -/
noncomputable def port_basis_u (d : ℕ) (x : Fin d) : Fin d × Fin d × Fin d → ℂ := fun ⟨a1, a2, c⟩ => if a1 = c ∧ a2 = x then (1 / (Real.sqrt d : ℂ)) else 0
