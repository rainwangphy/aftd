import AFTD.Prelude
import AFTD.Kb.Tcs.SevenListFullTransversalProfile
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight

/-!
# seven_list_pair_deletion_weight_bounds_2

Topic: combinatorics   Node: 3471ab116512

Provenance: helper lemma. Seven-list obstruction to the deletion induction for arXiv:2612.00371, Conjecture 8.2.

For the seven displayed deletions of the explicit seven-list family, the transversal number is two and each real minimal-transversal weight is at least the displayed rational number.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
open SevenListProfile SupportMaskBridge1521
open SupportWeightCert1521 (fullMasks)
namespace SevenListProfile
def covers14 : List (Finset (Fin 10)) := [{0,1,2}, {0,3,4}, {1,2,5}, {1,3,5}, {2,4,5}, {3,4,5}, {1,2,6}, {2,3,6}, {1,4,6}, {3,4,6}, {5,6}, {1,7}, {3,7}, {5,7}, {1,2,8}, {1,3,8}, {2,4,8}, {3,4,8}, {6,8}, {7,8}, {0,2,9}, {0,4,9}, {5,9}, {2,6,9}, {4,6,9}, {7,9}, {8,9}]
def covers15 : List (Finset (Fin 10)) := [{0,1,2}, {0,2,3}, {0,3,4}, {2,5}, {0,3,5}, {1,3,5}, {1,2,6}, {2,3,6}, {1,4,6}, {0,5,6}, {1,5,6}, {1,7}, {0,3,7}, {2,3,7}, {0,5,7}, {2,8}, {3,8}, {6,8}, {7,8}, {0,2,9}, {0,4,9}, {5,9}, {2,6,9}, {4,6,9}, {7,9}, {8,9}]
def covers16 : List (Finset (Fin 10)) := [{1,2}, {0,3,4}, {1,3,4}, {2,3,4}, {1,3,5}, {2,4,5}, {2,3,6}, {1,4,6}, {0,5,6}, {1,5,6}, {2,5,6}, {1,7}, {0,3,7}, {2,3,7}, {0,5,7}, {2,5,7}, {1,3,8}, {2,4,8}, {3,4,8}, {6,8}, {7,8}, {2,9}, {4,9}, {5,9}, {7,9}, {8,9}]
def covers17 : List (Finset (Fin 10)) := [{0,1,2}, {0,1,3}, {0,3,4}, {1,2,5}, {1,3,5}, {2,4,5}, {1,6}, {0,3,6}, {2,3,6}, {0,5,6}, {2,5,6}, {1,7}, {0,3,7}, {2,3,7}, {0,5,7}, {2,5,7}, {1,2,8}, {1,3,8}, {2,4,8}, {3,4,8}, {6,8}, {7,8}, {0,9}, {5,9}, {6,9}, {7,9}, {8,9}]
def covers18 : List (Finset (Fin 10)) := [{0,1,2}, {0,1,4}, {0,3,4}, {0,1,5}, {1,3,5}, {4,5}, {2,3,6}, {1,4,6}, {3,4,6}, {0,5,6}, {3,5,6}, {0,1,7}, {3,7}, {1,4,7}, {0,5,7}, {0,1,8}, {1,3,8}, {4,8}, {0,6,8}, {3,6,8}, {0,7,8}, {0,2,9}, {0,4,9}, {0,5,9}, {3,5,9}, {4,6,9}, {0,7,9}, {4,7,9}, {0,8,9}, {3,8,9}]
def covers19 : List (Finset (Fin 10)) := [{0,1,2}, {0,2,3}, {0,1,4}, {0,3,4}, {0,5}, {1,3,5}, {2,3,5}, {1,4,5}, {2,4,5}, {2,3,6}, {1,4,6}, {0,1,7}, {0,3,7}, {1,3,7}, {2,3,7}, {1,4,7}, {0,8}, {3,8}, {4,8}, {0,2,9}, {0,4,9}, {3,5,9}, {4,5,9}, {4,6,9}, {0,7,9}, {3,7,9}, {4,7,9}]
def covers20 : List (Finset (Fin 10)) := [{0,1,2}, {1,2,3}, {1,4}, {0,3,4}, {2,3,4}, {0,1,5}, {1,3,5}, {0,4,5}, {2,4,5}, {2,3,6}, {0,5,6}, {0,1,7}, {0,3,7}, {1,3,7}, {2,3,7}, {0,5,7}, {0,1,8}, {1,3,8}, {4,8}, {0,6,8}, {3,6,8}, {0,7,8}, {3,7,8}, {0,2,9}, {2,3,9}, {4,9}, {0,5,9}, {3,5,9}, {0,7,9}, {3,7,9}, {0,8,9}, {3,8,9}]
end SevenListProfile

theorem seven_list_pair_deletion_weight_bounds_2 :
    (finset_transversal_number (family (Finset.univ \ ({1,3} : Finset (Fin 7)))) = 2 ∧
      (2790:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({1,3} : Finset (Fin 7))))) ∧
    (finset_transversal_number (family (Finset.univ \ ({1,4} : Finset (Fin 7)))) = 2 ∧
      (2765:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({1,4} : Finset (Fin 7))))) ∧
    (finset_transversal_number (family (Finset.univ \ ({1,5} : Finset (Fin 7)))) = 2 ∧
      (2765:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({1,5} : Finset (Fin 7))))) ∧
    (finset_transversal_number (family (Finset.univ \ ({1,6} : Finset (Fin 7)))) = 2 ∧
      (2790:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({1,6} : Finset (Fin 7))))) ∧
    (finset_transversal_number (family (Finset.univ \ ({2,3} : Finset (Fin 7)))) = 2 ∧
      (2778:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({2,3} : Finset (Fin 7))))) ∧
    (finset_transversal_number (family (Finset.univ \ ({2,4} : Finset (Fin 7)))) = 2 ∧
      (2820:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({2,4} : Finset (Fin 7))))) ∧
    (finset_transversal_number (family (Finset.univ \ ({2,5} : Finset (Fin 7)))) = 2 ∧
      (2814:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({2,5} : Finset (Fin 7))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let J : Finset (Fin 7) := {0,2,4,5,6}
    have hJ : Finset.univ \ ({1,3} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{5,6}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers14.toFinset) (n := 2790)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers14.all (fun U => decide (Minimal {0,2,4,5,6} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers14.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers14.Nodup)]
        decide

  · let J : Finset (Fin 7) := {0,2,3,5,6}
    have hJ : Finset.univ \ ({1,4} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{2,5}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers15.toFinset) (n := 2765)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers15.all (fun U => decide (Minimal {0,2,3,5,6} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers15.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers15.Nodup)]
        decide

  · let J : Finset (Fin 7) := {0,2,3,4,6}
    have hJ : Finset.univ \ ({1,5} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{1,2}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers16.toFinset) (n := 2765)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers16.all (fun U => decide (Minimal {0,2,3,4,6} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers16.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers16.Nodup)]
        decide

  · let J : Finset (Fin 7) := {0,2,3,4,5}
    have hJ : Finset.univ \ ({1,6} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{1,6}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers17.toFinset) (n := 2790)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers17.all (fun U => decide (Minimal {0,2,3,4,5} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers17.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers17.Nodup)]
        decide

  · let J : Finset (Fin 7) := {0,1,4,5,6}
    have hJ : Finset.univ \ ({2,3} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{4,5}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers18.toFinset) (n := 2778)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers18.all (fun U => decide (Minimal {0,1,4,5,6} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers18.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers18.Nodup)]
        decide

  · let J : Finset (Fin 7) := {0,1,3,5,6}
    have hJ : Finset.univ \ ({2,4} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{0,5}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers19.toFinset) (n := 2820)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers19.all (fun U => decide (Minimal {0,1,3,5,6} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers19.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers19.Nodup)]
        decide

  · let J : Finset (Fin 7) := {0,1,3,4,6}
    have hJ : Finset.univ \ ({2,5} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{1,4}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers20.toFinset) (n := 2814)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers20.all (fun U => decide (Minimal {0,1,3,4,6} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers20.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers20.Nodup)]
        decide
