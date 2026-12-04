import AFTD.Prelude
import AFTD.Kb.Tcs.SevenListFullTransversalProfile
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight

/-!
# seven_list_pair_deletion_weight_bounds_1

Topic: combinatorics   Node: d29342afc480

Provenance: helper lemma. Seven-list obstruction to the deletion induction for arXiv:2612.00371, Conjecture 8.2.

For the seven displayed deletions of the explicit seven-list family, the transversal number is two and each real minimal-transversal weight is at least the displayed rational number.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
open SevenListProfile SupportMaskBridge1521
open SupportWeightCert1521 (fullMasks)
namespace SevenListProfile
def covers7 : List (Finset (Fin 10)) := [{0,1,2}, {0,2,4}, {0,3,4}, {1,2,5}, {1,3,5}, {2,4,5}, {2,6}, {0,4,6}, {1,4,6}, {0,5,6}, {1,5,6}, {0,7}, {1,7}, {2,7}, {1,2,8}, {1,3,8}, {2,4,8}, {3,4,8}, {6,8}, {7,8}, {0,2,9}, {0,4,9}, {5,9}, {4,6,9}, {7,9}, {8,9}]
def covers8 : List (Finset (Fin 10)) := [{0,1,2}, {0,4}, {0,1,5}, {1,3,5}, {1,4,5}, {2,4,5}, {0,2,6}, {2,3,6}, {1,4,6}, {2,4,6}, {0,5,6}, {0,7}, {1,3,7}, {2,3,7}, {1,4,7}, {2,4,7}, {0,1,8}, {1,3,8}, {4,8}, {0,6,8}, {3,6,8}, {3,7,8}, {0,2,9}, {0,5,9}, {3,5,9}, {4,5,9}, {4,6,9}, {3,7,9}, {4,7,9}, {0,8,9}, {3,8,9}]
def covers9 : List (Finset (Fin 10)) := [{0,1,2}, {0,2,4}, {0,3,4}, {1,3,5}, {2,4,5}, {3,4,5}, {0,2,6}, {2,3,6}, {4,6}, {0,5,6}, {3,5,6}, {0,7}, {3,7}, {4,7}, {1,3,8}, {2,4,8}, {3,4,8}, {0,6,8}, {3,6,8}, {0,2,9}, {0,4,9}, {0,5,9}, {3,5,9}, {4,5,9}, {0,8,9}, {3,8,9}, {4,8,9}]
def covers10 : List (Finset (Fin 10)) := [{0,2}, {0,3,4}, {0,3,5}, {1,3,5}, {2,3,5}, {2,4,5}, {2,3,6}, {0,4,6}, {1,4,6}, {2,4,6}, {0,5,6}, {0,7}, {1,3,7}, {2,3,7}, {1,4,7}, {2,4,7}, {3,8}, {2,4,8}, {0,6,8}, {4,6,8}, {4,7,8}, {0,4,9}, {0,5,9}, {3,5,9}, {4,5,9}, {4,6,9}, {3,7,9}, {4,7,9}, {0,8,9}, {4,8,9}]
def covers11 : List (Finset (Fin 10)) := [{0,1,2}, {1,2,3}, {2,4}, {0,3,4}, {1,3,4}, {1,3,5}, {0,2,6}, {2,3,6}, {0,4,6}, {1,4,6}, {0,5,6}, {0,7}, {1,3,7}, {2,3,7}, {1,4,7}, {1,3,8}, {3,4,8}, {0,6,8}, {3,6,8}, {4,6,8}, {3,7,8}, {4,7,8}, {0,2,9}, {2,3,9}, {4,9}, {0,5,9}, {3,5,9}, {3,7,9}, {0,8,9}, {3,8,9}]
def covers12 : List (Finset (Fin 10)) := [{0,1,2}, {0,1,3}, {0,2,4}, {0,3,4}, {1,3,5}, {2,4,5}, {0,6}, {1,3,6}, {2,3,6}, {1,4,6}, {2,4,6}, {0,7}, {1,3,7}, {2,3,7}, {1,4,7}, {2,4,7}, {1,3,8}, {2,4,8}, {3,4,8}, {3,6,8}, {4,6,8}, {3,7,8}, {4,7,8}, {0,9}, {3,5,9}, {4,5,9}, {3,6,9}, {4,6,9}, {3,7,9}, {4,7,9}, {3,8,9}, {4,8,9}]
def covers13 : List (Finset (Fin 10)) := [{0,1,2}, {0,1,4}, {0,3,4}, {1,5}, {0,4,5}, {2,4,5}, {1,2,6}, {2,3,6}, {1,4,6}, {0,5,6}, {2,5,6}, {1,7}, {0,3,7}, {2,3,7}, {0,5,7}, {2,5,7}, {1,8}, {4,8}, {6,8}, {7,8}, {0,2,9}, {0,4,9}, {5,9}, {2,6,9}, {4,6,9}, {7,9}, {8,9}]
end SevenListProfile

theorem seven_list_pair_deletion_weight_bounds_1 :
    (finset_transversal_number (family (Finset.univ \ ({0,1} : Finset (Fin 7)))) = 2 ∧
      (2765:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({0,1} : Finset (Fin 7))))) ∧
    (finset_transversal_number (family (Finset.univ \ ({0,2} : Finset (Fin 7)))) = 2 ∧
      (2784:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({0,2} : Finset (Fin 7))))) ∧
    (finset_transversal_number (family (Finset.univ \ ({0,3} : Finset (Fin 7)))) = 2 ∧
      (2820:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({0,3} : Finset (Fin 7))))) ∧
    (finset_transversal_number (family (Finset.univ \ ({0,4} : Finset (Fin 7)))) = 2 ∧
      (2778:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({0,4} : Finset (Fin 7))))) ∧
    (finset_transversal_number (family (Finset.univ \ ({0,5} : Finset (Fin 7)))) = 2 ∧
      (2778:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({0,5} : Finset (Fin 7))))) ∧
    (finset_transversal_number (family (Finset.univ \ ({0,6} : Finset (Fin 7)))) = 2 ∧
      (2814:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({0,6} : Finset (Fin 7))))) ∧
    (finset_transversal_number (family (Finset.univ \ ({1,2} : Finset (Fin 7)))) = 2 ∧
      (2790:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({1,2} : Finset (Fin 7))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let J : Finset (Fin 7) := {2,3,4,5,6}
    have hJ : Finset.univ \ ({0,1} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{2,6}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers7.toFinset) (n := 2765)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers7.all (fun U => decide (Minimal {2,3,4,5,6} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers7.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers7.Nodup)]
        decide

  · let J : Finset (Fin 7) := {1,3,4,5,6}
    have hJ : Finset.univ \ ({0,2} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{0,4}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers8.toFinset) (n := 2784)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers8.all (fun U => decide (Minimal {1,3,4,5,6} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers8.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers8.Nodup)]
        decide

  · let J : Finset (Fin 7) := {1,2,4,5,6}
    have hJ : Finset.univ \ ({0,3} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{4,6}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers9.toFinset) (n := 2820)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers9.all (fun U => decide (Minimal {1,2,4,5,6} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers9.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers9.Nodup)]
        decide

  · let J : Finset (Fin 7) := {1,2,3,5,6}
    have hJ : Finset.univ \ ({0,4} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{0,2}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers10.toFinset) (n := 2778)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers10.all (fun U => decide (Minimal {1,2,3,5,6} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers10.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers10.Nodup)]
        decide

  · let J : Finset (Fin 7) := {1,2,3,4,6}
    have hJ : Finset.univ \ ({0,5} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{2,4}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers11.toFinset) (n := 2778)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers11.all (fun U => decide (Minimal {1,2,3,4,6} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers11.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers11.Nodup)]
        decide

  · let J : Finset (Fin 7) := {1,2,3,4,5}
    have hJ : Finset.univ \ ({0,6} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{0,6}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers12.toFinset) (n := 2814)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers12.all (fun U => decide (Minimal {1,2,3,4,5} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers12.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers12.Nodup)]
        decide

  · let J : Finset (Fin 7) := {0,3,4,5,6}
    have hJ : Finset.univ \ ({1,2} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{1,5}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers13.toFinset) (n := 2790)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers13.all (fun U => decide (Minimal {0,3,4,5,6} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers13.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers13.Nodup)]
        decide
