import AFTD.Prelude
import AFTD.Kb.NumberTheory.ResidueTrapCountingInequalities

/-!
# residue_trap_order_seventeen_exponents

Topic: elementary_number_theory   Node: 3bd3a91f7719

Provenance: helper lemma. arXiv:2612.07791 Appendix A

The real numbers w = 16, β = 6, γ = 94, and θ = 8 satisfy residue_trap_counting_inequalities 16 6 94 8.
-/

/-- The explicit exponents β = 6, γ = 94, θ = 8 satisfy the residue-trap counting inequalities at w = 16 (order k = 17). -/
theorem residue_trap_order_seventeen_exponents :
    residue_trap_counting_inequalities 16 6 94 8 := by
  unfold residue_trap_counting_inequalities
  norm_num
