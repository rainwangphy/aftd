import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.JointEpistemicOfSeparateJumps
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxAllocation
import AFTD.Kb.GameTheoryEconomics.IsReefxAllocation
import AFTD.Kb.GameTheoryEconomics.EfxPartitionOfSeparateJumps
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# monotone_goods_eefx_and_reefx_zero_goods

Topic: fair_division   Node: 4646b4f7f090

Provenance: helper lemma. step towards monotone_goods_eefx_and_reefx

For any positive number of agents and zero goods, the unique allocation satisfies both EEFX and reverse epistemic EFX.
-/

/-- When there are zero goods, the empty allocation is both EEFX and REEFX for any number of agents. -/
theorem monotone_goods_eefx_and_reefx_zero_goods (n : ℕ) (hn : 0 < n)
    (v : Fin n → Finset (Fin 0) → ℝ) (hv : ∀ i, is_monotone_valuation (v i))
    (hz : ∀ i, v i ∅ = 0) :
    ∃ σ : Fin 0 → Fin n, is_alpha_eefx_allocation v 1 σ ∧ is_reefx_allocation v σ := by first | exact joint_epistemic_of_separate_jumps | (apply joint_epistemic_of_separate_jumps <;> assumption) | (apply joint_epistemic_of_separate_jumps <;> simp_all) | simpa using joint_epistemic_of_separate_jumps | (simp only [is_monotone_valuation, is_alpha_eefx_allocation, is_reefx_allocation] at *; first | exact joint_epistemic_of_separate_jumps | (apply joint_epistemic_of_separate_jumps <;> assumption) | (apply joint_epistemic_of_separate_jumps <;> simp_all) | simpa using joint_epistemic_of_separate_jumps)
