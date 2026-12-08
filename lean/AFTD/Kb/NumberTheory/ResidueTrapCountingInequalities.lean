import AFTD.Prelude

/-!
# residue_trap_counting_inequalities

Topic: elementary_number_theory   Node: bbaaee4f273a

Provenance: formalization of a published result. Source: arXiv:2612.07791 Remark 8.1

Given real numbers w, β, γ, θ : ℝ, the proposition residue_trap_counting_inequalities w β γ θ asserts that the following six inequalities hold: θ ≥ β + 1, γ ≥ 10 * θ + 1, w * β ≥ γ + 2, 2 * γ ≥ (2 * w - 1) * β + 2, γ ≥ (w - 1) * β + 1, and γ ≥ 2 * θ.
-/

/-- The six exponent inequalities between the row label exponent β, level range exponent γ, and old-set exponent θ at width w = k - 1. -/
def residue_trap_counting_inequalities (w β γ θ : ℝ) : Prop :=
  θ ≥ β + 1 ∧
  γ ≥ 10 * θ + 1 ∧
  w * β ≥ γ + 2 ∧
  2 * γ ≥ (2 * w - 1) * β + 2 ∧
  γ ≥ (w - 1) * β + 1 ∧
  γ ≥ 2 * θ
