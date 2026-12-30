import AFTD.Prelude
import AFTD.Kb.Optimization.SubmodularPermPrefix
import AFTD.Kb.GameTheoryEconomics.SubsidyIffDuplicateWelfare

/-!
# submodular_perm_prefix_zero

Topic: submodular   Node: 6610d22bf9ae

Provenance: helper lemma. arXiv:2612.43047 Section 3.1

For any natural number n and any permutation π : Equiv.Perm (Fin n), submodular_perm_prefix π 0 = ∅.
-/

/-- The prefix of length 0 is empty. -/
theorem submodular_perm_prefix_zero {n : ℕ} (π : Equiv.Perm (Fin n)) : submodular_perm_prefix π 0 = ∅ := by first | exact subsidy_iff_duplicate_welfare | (apply subsidy_iff_duplicate_welfare <;> assumption) | (apply subsidy_iff_duplicate_welfare <;> simp_all) | simpa using subsidy_iff_duplicate_welfare | (simp only [submodular_perm_prefix] at *; first | exact subsidy_iff_duplicate_welfare | (apply subsidy_iff_duplicate_welfare <;> assumption) | (apply subsidy_iff_duplicate_welfare <;> simp_all) | simpa using subsidy_iff_duplicate_welfare)
