import AFTD.Prelude
import AFTD.Kb.Tcs.RenyiDiv

/-!
# jeffreys_renyi_div

Topic: information   Node: 7e94a9ca1013

Provenance: formalization of a published result. Source: arXiv:2612.13851 Eq. (3)

For real order ρ ≠ 1 and distributions P₀, P₁ on a finite type α, the Jeffreys-Rényi divergence is D_ρ^J(P₀, P₁) = D_ρ(P₀ ‖ P₁) + D_ρ(P₁ ‖ P₀).
-/

/-- Jeffreys-Rényi divergence of order ρ ≠ 1 between probability vectors, defined as the sum of directional Rényi divergences. -/
noncomputable def jeffreys_renyi_div (ρ : ℝ) {α : Type*} [Fintype α] (P₀ P₁ : α → ℝ) : ℝ :=
  renyi_div ρ P₀ P₁ + renyi_div ρ P₁ P₀
