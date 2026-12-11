import AFTD.Prelude

/-!
# renyi_div

Topic: information   Node: 7adf83d1d7fb

Provenance: formalization of a published result. Source: arXiv:2612.13851 Eq. (2)

For real order ρ ≠ 1 and distributions P₀, P₁ on a finite type α, the directional Rényi divergence is D_ρ(P₀ ‖ P₁) = (1 / (ρ - 1)) * log (∑_x P₀(x)^ρ * P₁(x)^(1 - ρ)).
-/

/-- Rényi divergence of order ρ ≠ 1 between probability vectors on a finite type α. -/
noncomputable def renyi_div (ρ : ℝ) {α : Type*} [Fintype α] (P₀ P₁ : α → ℝ) : ℝ :=
  (1 / (ρ - 1)) * Real.log (∑ x, (P₀ x) ^ ρ * (P₁ x) ^ (1 - ρ))
