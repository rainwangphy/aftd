import AFTD.Prelude
import AFTD.Kb.Tcs.SevenListFullTransversalProfile
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight

/-!
# seven_list_single_deletion_weight_bounds

Topic: combinatorics   Node: 41d3fc848f26

Provenance: helper lemma. Seven-list obstruction to the deletion induction for arXiv:2612.00371, Conjecture 8.2.

For the seven displayed deletions of the explicit seven-list family, the transversal number is two and each real minimal-transversal weight is at least the displayed rational number.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
open SevenListProfile SupportMaskBridge1521
open SupportWeightCert1521 (fullMasks)
namespace SevenListProfile
def covers0 : List (Finset (Fin 10)) := [{0,1,2}, {0,2,4}, {0,3,4}, {1,3,5}, {2,4,5}, {0,2,6}, {2,3,6}, {0,4,6}, {1,4,6}, {2,4,6}, {0,5,6}, {0,7}, {1,3,7}, {2,3,7}, {1,4,7}, {2,4,7}, {1,3,8}, {2,4,8}, {3,4,8}, {0,6,8}, {3,6,8}, {4,6,8}, {3,7,8}, {4,7,8}, {0,2,9}, {0,4,9}, {0,5,9}, {3,5,9}, {4,5,9}, {4,6,9}, {3,7,9}, {4,7,9}, {0,8,9}, {3,8,9}, {4,8,9}]
def covers1 : List (Finset (Fin 10)) := [{0,1,2}, {0,3,4}, {1,2,5}, {1,3,5}, {2,4,5}, {1,2,6}, {2,3,6}, {1,4,6}, {0,5,6}, {1,5,6}, {2,5,6}, {1,7}, {0,3,7}, {2,3,7}, {0,5,7}, {2,5,7}, {1,2,8}, {1,3,8}, {2,4,8}, {3,4,8}, {6,8}, {7,8}, {0,2,9}, {0,4,9}, {5,9}, {2,6,9}, {4,6,9}, {7,9}, {8,9}]
def covers2 : List (Finset (Fin 10)) := [{0,1,2}, {0,1,4}, {0,3,4}, {0,1,5}, {1,3,5}, {0,4,5}, {1,4,5}, {2,4,5}, {2,3,6}, {1,4,6}, {0,5,6}, {0,1,7}, {0,3,7}, {1,3,7}, {2,3,7}, {1,4,7}, {0,5,7}, {0,1,8}, {1,3,8}, {4,8}, {0,6,8}, {3,6,8}, {0,7,8}, {3,7,8}, {0,2,9}, {0,4,9}, {0,5,9}, {3,5,9}, {4,5,9}, {4,6,9}, {0,7,9}, {3,7,9}, {4,7,9}, {0,8,9}, {3,8,9}]
def covers3 : List (Finset (Fin 10)) := [{0,1,2}, {0,3,4}, {1,3,5}, {2,4,5}, {3,4,5}, {2,3,6}, {1,4,6}, {3,4,6}, {0,5,6}, {3,5,6}, {4,5,6}, {0,1,7}, {3,7}, {1,4,7}, {0,5,7}, {4,5,7}, {1,3,8}, {2,4,8}, {3,4,8}, {0,6,8}, {3,6,8}, {4,6,8}, {0,7,8}, {4,7,8}, {0,2,9}, {0,4,9}, {0,5,9}, {3,5,9}, {4,5,9}, {4,6,9}, {0,7,9}, {4,7,9}, {0,8,9}, {3,8,9}, {4,8,9}]
def covers4 : List (Finset (Fin 10)) := [{0,1,2}, {0,2,3}, {0,3,4}, {0,2,5}, {0,3,5}, {1,3,5}, {2,3,5}, {2,4,5}, {2,3,6}, {1,4,6}, {0,5,6}, {0,1,7}, {0,3,7}, {1,3,7}, {2,3,7}, {1,4,7}, {0,5,7}, {0,2,8}, {3,8}, {2,4,8}, {0,6,8}, {4,6,8}, {0,7,8}, {4,7,8}, {0,2,9}, {0,4,9}, {0,5,9}, {3,5,9}, {4,5,9}, {4,6,9}, {0,7,9}, {3,7,9}, {4,7,9}, {0,8,9}, {4,8,9}]
def covers5 : List (Finset (Fin 10)) := [{0,1,2}, {1,2,3}, {1,2,4}, {0,3,4}, {1,3,4}, {2,3,4}, {1,3,5}, {2,4,5}, {2,3,6}, {1,4,6}, {0,5,6}, {0,1,7}, {0,3,7}, {1,3,7}, {2,3,7}, {1,4,7}, {0,5,7}, {1,3,8}, {2,4,8}, {3,4,8}, {0,6,8}, {3,6,8}, {4,6,8}, {0,7,8}, {3,7,8}, {4,7,8}, {0,2,9}, {2,3,9}, {4,9}, {0,5,9}, {3,5,9}, {0,7,9}, {3,7,9}, {0,8,9}, {3,8,9}]
def covers6 : List (Finset (Fin 10)) := [{0,1,2}, {0,1,3}, {0,3,4}, {1,3,5}, {2,4,5}, {0,1,6}, {0,3,6}, {1,3,6}, {2,3,6}, {1,4,6}, {0,5,6}, {0,1,7}, {0,3,7}, {1,3,7}, {2,3,7}, {1,4,7}, {0,5,7}, {1,3,8}, {2,4,8}, {3,4,8}, {0,6,8}, {3,6,8}, {4,6,8}, {0,7,8}, {3,7,8}, {4,7,8}, {0,9}, {3,5,9}, {4,5,9}, {3,6,9}, {4,6,9}, {3,7,9}, {4,7,9}, {3,8,9}, {4,8,9}]
end SevenListProfile

theorem seven_list_single_deletion_weight_bounds :
    (finset_transversal_number (family (Finset.univ \ ({0} : Finset (Fin 7)))) = 2 ∧
      (2418:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({0} : Finset (Fin 7))))) ∧
    (finset_transversal_number (family (Finset.univ \ ({1} : Finset (Fin 7)))) = 2 ∧
      (2303:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({1} : Finset (Fin 7))))) ∧
    (finset_transversal_number (family (Finset.univ \ ({2} : Finset (Fin 7)))) = 2 ∧
      (2418:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({2} : Finset (Fin 7))))) ∧
    (finset_transversal_number (family (Finset.univ \ ({3} : Finset (Fin 7)))) = 2 ∧
      (2418:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({3} : Finset (Fin 7))))) ∧
    (finset_transversal_number (family (Finset.univ \ ({4} : Finset (Fin 7)))) = 2 ∧
      (2418:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({4} : Finset (Fin 7))))) ∧
    (finset_transversal_number (family (Finset.univ \ ({5} : Finset (Fin 7)))) = 2 ∧
      (2418:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({5} : Finset (Fin 7))))) ∧
    (finset_transversal_number (family (Finset.univ \ ({6} : Finset (Fin 7)))) = 2 ∧
      (2418:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({6} : Finset (Fin 7))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let J : Finset (Fin 7) := {1,2,3,4,5,6}
    have hJ : Finset.univ \ ({0} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{0,7}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers0.toFinset) (n := 2418)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers0.all (fun U => decide (Minimal {1,2,3,4,5,6} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers0.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers0.Nodup)]
        decide

  · let J : Finset (Fin 7) := {0,2,3,4,5,6}
    have hJ : Finset.univ \ ({1} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{1,7}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers1.toFinset) (n := 2303)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers1.all (fun U => decide (Minimal {0,2,3,4,5,6} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers1.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers1.Nodup)]
        decide

  · let J : Finset (Fin 7) := {0,1,3,4,5,6}
    have hJ : Finset.univ \ ({2} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{4,8}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers2.toFinset) (n := 2418)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers2.all (fun U => decide (Minimal {0,1,3,4,5,6} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers2.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers2.Nodup)]
        decide

  · let J : Finset (Fin 7) := {0,1,2,4,5,6}
    have hJ : Finset.univ \ ({3} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{3,7}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers3.toFinset) (n := 2418)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers3.all (fun U => decide (Minimal {0,1,2,4,5,6} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers3.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers3.Nodup)]
        decide

  · let J : Finset (Fin 7) := {0,1,2,3,5,6}
    have hJ : Finset.univ \ ({4} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{3,8}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers4.toFinset) (n := 2418)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers4.all (fun U => decide (Minimal {0,1,2,3,5,6} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers4.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers4.Nodup)]
        decide

  · let J : Finset (Fin 7) := {0,1,2,3,4,6}
    have hJ : Finset.univ \ ({5} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{4,9}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers5.toFinset) (n := 2418)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers5.all (fun U => decide (Minimal {0,1,2,3,4,6} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers5.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers5.Nodup)]
        decide

  · let J : Finset (Fin 7) := {0,1,2,3,4,5}
    have hJ : Finset.univ \ ({6} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{0,9}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers6.toFinset) (n := 2418)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers6.all (fun U => decide (Minimal {0,1,2,3,4,5} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers6.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers6.Nodup)]
        decide
