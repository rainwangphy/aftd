import AFTD.Prelude

/-!
# residue_trap_bounds_at_eleven

Topic: elementary_number_theory   Node: a20d9649fa2b

Provenance: formalization of a published result. Source: arXiv:2612.07791 Remark 8.1

For real parameters β, γ, θ satisfying the three core residue-trap inequalities θ ≥ β + 1, γ ≥ 10 * θ + 1, and 11 * β ≥ γ + 2, one has β ≥ 13, θ ≥ 14, and γ ≥ 141.
-/

/-- At width w = 11, any solution to the core inequalities satisfies β ≥ 13, θ ≥ 14, and γ ≥ 141. -/
theorem residue_trap_bounds_at_eleven (β γ θ : ℝ)
    (h1 : θ ≥ β + 1) (h2 : γ ≥ 10 * θ + 1) (h3 : 11 * β ≥ γ + 2) :
    β ≥ 13 ∧ θ ≥ 14 ∧ γ ≥ 141 := by
  refine ⟨by linarith, by linarith, by linarith⟩
