import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubtractionDualMutualIffPartition
import AFTD.Kb.GameTheoryEconomics.SubtractionDualCriterion
import AFTD.Kb.GameTheoryEconomics.ZeroNotMemSubtractionDual
import AFTD.Kb.GameTheoryEconomics.IsReflexiveSubtractionSet
import AFTD.Kb.GameTheoryEconomics.SubtractionDual

/-!
# subtraction_reflexive_iff_partition

Topic: combinatorial_games   Node: f5061286cad4

Provenance: formalization of a published result. Source: arXiv:2612.03458 Theorem 1.1 (Reflexivity Criteria and Minimality in Subtraction Games)

For any natural number n and any subset S ⊆ (Fin n → ℕ) not containing 0, S is a reflexive subtraction set (meaning (S*)* = S) if and only if {0} ∪ subtraction_dual S ∪ S ∪ (subtraction_dual S + S) = Set.univ and the list of sets [{0}, subtraction_dual S, S, subtraction_dual S + S] is pairwise disjoint.
-/

open Pointwise in
/-- A subtraction set S is reflexive if and only if the position space is partitioned into {0}, S*, S, and S* + S. -/
theorem subtraction_reflexive_iff_partition {n : ℕ} {S : Set (Fin n → ℕ)} (hS : 0 ∉ S) :
    is_reflexive_subtraction_set S ↔
      ({0} ∪ subtraction_dual S ∪ S ∪ (subtraction_dual S + S) = (Set.univ : Set (Fin n → ℕ)) ∧
        [({0} : Set (Fin n → ℕ)), subtraction_dual S, S, subtraction_dual S + S].Pairwise Disjoint) := by
  have h := subtraction_dual_mutual_iff_partition (S := S) (T := subtraction_dual S) hS
    (zero_not_mem_subtraction_dual S)
  simp only [is_reflexive_subtraction_set]
  constructor
  · intro hrefl
    exact h.mp ⟨rfl, hrefl.symm⟩
  · intro hpart
    exact (h.mpr hpart).2.symm
