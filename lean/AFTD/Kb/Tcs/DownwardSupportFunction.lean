import AFTD.Prelude

/-!
# downward_support_function

Topic: online_algorithms   Node: 6458f20a4134

Provenance: formalization of a published result. Source: arXiv:2612.39816, Section 2, line 117

The support function h_𝒢 of a family 𝒢 of subsets of [m] maps d in ℝᵐ to the maximum over S in 𝒢 of the sum of d on S, or 0 if 𝒢 is empty.
-/

/-- The support function of a family of subsets of Fin m. -/
noncomputable def downward_support_function {m : ℕ} (𝒢 : Finset (Finset (Fin m))) (d : Fin m → ℝ) : ℝ :=
  if h : 𝒢.Nonempty then 𝒢.sup' h (fun S => ∑ i ∈ S, d i) else 0
