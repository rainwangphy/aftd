import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.JointEpistemicOfEfxPartition
import AFTD.Kb.GameTheoryEconomics.EfxPartitionOfSeparateJumps
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxAllocation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsReefxAllocation

/-!
# joint_epistemic_of_separate_jumps

Topic: fair_division   Node: 0902580def68

Provenance: helper lemma. OP-4721, IN-3658. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Direct application to the joint question.

Both epistemic guarantees hold for monotone goods when no single good enables the two strict substitutions of efx_partition_of_separate_jumps from disjoint starting bundles.
-/

theorem joint_epistemic_of_separate_jumps {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ) (hv : ∀ i, is_monotone_valuation (v i))
    (sep : ∀ (g : Fin m) (i j : Fin n), i ≠ j → ∀ (A B : Finset (Fin m)), Disjoint A B →
      JointEFX.Jump (v i) g A → ¬JointEFX.Jump (v j) g B) :
    ∃ σ : Fin m → Fin n, is_alpha_eefx_allocation v 1 σ ∧ is_reefx_allocation v σ := by
  obtain ⟨X,dis,full,fair⟩ := efx_partition_of_separate_jumps hn v hv sep
  exact joint_epistemic_of_efx_partition v X dis full fair
