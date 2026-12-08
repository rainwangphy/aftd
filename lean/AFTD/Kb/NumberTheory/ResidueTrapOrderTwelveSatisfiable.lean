import AFTD.Prelude
import AFTD.Kb.NumberTheory.ResidueTrapCountingInequalities

/-!
# residue_trap_order_twelve_satisfiable

Topic: elementary_number_theory   Node: 583da093e381

Provenance: formalization of a published result. Source: arXiv:2612.07791 Remark 8.1

There exist real numbers β, γ, θ : ℝ such that 0 < β, 0 < γ, 0 < θ, and residue_trap_counting_inequalities 11 β γ θ holds, satisfying the six residue-trap counting inequalities at width w = 11 (order k = 12).
-/

/-- Solvability of the residue-trap counting inequalities at order 12 (width w = 11). -/
theorem residue_trap_order_twelve_satisfiable :
    ∃ (β γ θ : ℝ), 0 < β ∧ 0 < γ ∧ 0 < θ ∧ residue_trap_counting_inequalities 11 β γ θ := by
  use 13, 141, 14
  unfold residue_trap_counting_inequalities
  norm_num
