import AFTD.Prelude
import AFTD.Kb.NumberTheory.ResidueTrapCountingInequalities

/-!
# residue_trap_not_satisfied_toy

Topic: elementary_number_theory   Node: 8e57f210906e

Provenance: helper lemma. arXiv:2612.07791 Remark 8.1

The real numbers w = 10, β = 1, γ = 1, and θ = 1 do not satisfy residue_trap_counting_inequalities 10 1 1 1.
-/

/-- At width w = 10, the parameters β = 1, γ = 1, θ = 1 do not satisfy the residue-trap counting inequalities. -/
theorem residue_trap_not_satisfied_toy :
    ¬ residue_trap_counting_inequalities 10 1 1 1 := by
  unfold residue_trap_counting_inequalities
  intro h
  linarith [h.1, h.2.1]
