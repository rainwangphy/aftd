import AFTD.Prelude

/-!
# jeffreys_renyi_admissible

Topic: information   Node: f983b579ab9d

Provenance: formalization of a published result. Source: arXiv:2612.13851 Eq. (4)

Given a real parameter ρ, a finite type α, and distributions P₀, P₁ : α → ℝ, `jeffreys_renyi_admissible ρ P₀ P₁` is the proposition that P₀ ∈ stdSimplex ℝ α, P₁ ∈ stdSimplex ℝ α, P₀ ≠ P₁, and: if ρ < 1, there exists x : α such that 0 < P₀ x and 0 < P₁ x; and if ρ ≥ 1, then for all x : α, 0 < P₀ x ↔ 0 < P₁ x.
-/

/-- Admissibility condition for input distribution pairs (P₀, P₁) in the order-ρ Jeffreys-Rényi SDPI coefficient, requiring 0 < D_ρ^J(P₀, P₁) < ∞. -/
def jeffreys_renyi_admissible (ρ : ℝ) {α : Type*} [Fintype α] (P₀ P₁ : α → ℝ) : Prop :=
  P₀ ∈ stdSimplex ℝ α ∧ P₁ ∈ stdSimplex ℝ α ∧ P₀ ≠ P₁ ∧
    (if ρ < 1 then ∃ x, 0 < P₀ x ∧ 0 < P₁ x else ∀ x, 0 < P₀ x ↔ 0 < P₁ x)
