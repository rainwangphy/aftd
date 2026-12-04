import AFTD.Prelude
import AFTD.Kb.Tcs.SevenListFullTransversalProfile
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight

/-!
# seven_list_pair_deletion_weight_bounds_3

Topic: combinatorics   Node: 65a112595941

Provenance: helper lemma. Seven-list obstruction to the deletion induction for arXiv:2612.00371, Conjecture 8.2.

For the seven displayed deletions of the explicit seven-list family, the transversal number is two and each real minimal-transversal weight is at least the displayed rational number.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
open SevenListProfile SupportMaskBridge1521
open SupportWeightCert1521 (fullMasks)
namespace SevenListProfile
def covers21 : List (Finset (Fin 10)) := [{0,1}, {0,3,4}, {1,3,5}, {0,4,5}, {1,4,5}, {2,4,5}, {0,3,6}, {1,3,6}, {2,3,6}, {1,4,6}, {0,5,6}, {0,3,7}, {1,3,7}, {2,3,7}, {1,4,7}, {0,5,7}, {1,3,8}, {4,8}, {0,6,8}, {3,6,8}, {0,7,8}, {3,7,8}, {0,9}, {3,5,9}, {4,5,9}, {3,6,9}, {4,6,9}, {3,7,9}, {4,7,9}, {3,8,9}]
def covers22 : List (Finset (Fin 10)) := [{0,1,2}, {0,2,3}, {0,3,4}, {0,2,5}, {3,5}, {2,4,5}, {2,3,6}, {1,4,6}, {3,4,6}, {0,5,6}, {4,5,6}, {0,1,7}, {3,7}, {1,4,7}, {0,5,7}, {4,5,7}, {0,2,8}, {3,8}, {2,4,8}, {0,6,8}, {4,6,8}, {0,7,8}, {4,7,8}, {0,2,9}, {0,4,9}, {0,5,9}, {4,5,9}, {4,6,9}, {0,7,9}, {4,7,9}, {0,8,9}, {4,8,9}]
def covers23 : List (Finset (Fin 10)) := [{0,1,2}, {1,2,3}, {1,2,4}, {3,4}, {1,3,5}, {2,4,5}, {2,3,6}, {1,4,6}, {0,5,6}, {3,5,6}, {4,5,6}, {0,1,7}, {3,7}, {1,4,7}, {0,5,7}, {4,5,7}, {1,3,8}, {2,4,8}, {0,6,8}, {3,6,8}, {4,6,8}, {0,7,8}, {4,7,8}, {0,2,9}, {2,3,9}, {4,9}, {0,5,9}, {3,5,9}, {0,7,9}, {0,8,9}, {3,8,9}]
def covers24 : List (Finset (Fin 10)) := [{0,1,2}, {0,1,3}, {0,3,4}, {1,3,5}, {2,4,5}, {3,4,5}, {0,1,6}, {3,6}, {1,4,6}, {0,5,6}, {4,5,6}, {0,1,7}, {3,7}, {1,4,7}, {0,5,7}, {4,5,7}, {1,3,8}, {2,4,8}, {3,4,8}, {0,6,8}, {4,6,8}, {0,7,8}, {4,7,8}, {0,9}, {3,5,9}, {4,5,9}, {4,6,9}, {4,7,9}, {3,8,9}, {4,8,9}]
def covers25 : List (Finset (Fin 10)) := [{0,1,2}, {2,3}, {1,2,4}, {0,3,4}, {1,3,4}, {0,2,5}, {0,3,5}, {1,3,5}, {2,4,5}, {1,4,6}, {0,5,6}, {0,1,7}, {0,3,7}, {1,3,7}, {1,4,7}, {0,5,7}, {0,2,8}, {3,8}, {2,4,8}, {0,6,8}, {4,6,8}, {0,7,8}, {4,7,8}, {0,2,9}, {4,9}, {0,5,9}, {3,5,9}, {0,7,9}, {3,7,9}, {0,8,9}]
def covers26 : List (Finset (Fin 10)) := [{0,1,2}, {0,3}, {0,2,5}, {1,3,5}, {2,3,5}, {2,4,5}, {0,1,6}, {1,3,6}, {2,3,6}, {1,4,6}, {0,5,6}, {0,1,7}, {1,3,7}, {2,3,7}, {1,4,7}, {0,5,7}, {0,2,8}, {3,8}, {2,4,8}, {0,6,8}, {4,6,8}, {0,7,8}, {4,7,8}, {0,9}, {3,5,9}, {4,5,9}, {3,6,9}, {4,6,9}, {3,7,9}, {4,7,9}, {4,8,9}]
def covers27 : List (Finset (Fin 10)) := [{0,1,2}, {1,3}, {1,2,4}, {0,3,4}, {2,3,4}, {2,4,5}, {0,1,6}, {0,3,6}, {2,3,6}, {1,4,6}, {0,5,6}, {0,1,7}, {0,3,7}, {2,3,7}, {1,4,7}, {0,5,7}, {2,4,8}, {3,4,8}, {0,6,8}, {3,6,8}, {4,6,8}, {0,7,8}, {3,7,8}, {4,7,8}, {0,9}, {3,9}, {4,9}]
end SevenListProfile

theorem seven_list_pair_deletion_weight_bounds_3 :
    (finset_transversal_number (family (Finset.univ \ ({2,6} : Finset (Fin 7)))) = 2 ∧
      (2778:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({2,6} : Finset (Fin 7))))) ∧
    (finset_transversal_number (family (Finset.univ \ ({3,4} : Finset (Fin 7)))) = 2 ∧
      (2814:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({3,4} : Finset (Fin 7))))) ∧
    (finset_transversal_number (family (Finset.univ \ ({3,5} : Finset (Fin 7)))) = 2 ∧
      (2784:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({3,5} : Finset (Fin 7))))) ∧
    (finset_transversal_number (family (Finset.univ \ ({3,6} : Finset (Fin 7)))) = 2 ∧
      (2778:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({3,6} : Finset (Fin 7))))) ∧
    (finset_transversal_number (family (Finset.univ \ ({4,5} : Finset (Fin 7)))) = 2 ∧
      (2778:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({4,5} : Finset (Fin 7))))) ∧
    (finset_transversal_number (family (Finset.univ \ ({4,6} : Finset (Fin 7)))) = 2 ∧
      (2784:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({4,6} : Finset (Fin 7))))) ∧
    (finset_transversal_number (family (Finset.univ \ ({5,6} : Finset (Fin 7)))) = 2 ∧
      (2820:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ ({5,6} : Finset (Fin 7))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let J : Finset (Fin 7) := {0,1,3,4,5}
    have hJ : Finset.univ \ ({2,6} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{0,1}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers21.toFinset) (n := 2778)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers21.all (fun U => decide (Minimal {0,1,3,4,5} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers21.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers21.Nodup)]
        decide

  · let J : Finset (Fin 7) := {0,1,2,5,6}
    have hJ : Finset.univ \ ({3,4} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{3,5}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers22.toFinset) (n := 2814)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers22.all (fun U => decide (Minimal {0,1,2,5,6} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers22.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers22.Nodup)]
        decide

  · let J : Finset (Fin 7) := {0,1,2,4,6}
    have hJ : Finset.univ \ ({3,5} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{3,4}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers23.toFinset) (n := 2784)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers23.all (fun U => decide (Minimal {0,1,2,4,6} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers23.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers23.Nodup)]
        decide

  · let J : Finset (Fin 7) := {0,1,2,4,5}
    have hJ : Finset.univ \ ({3,6} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{3,6}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers24.toFinset) (n := 2778)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers24.all (fun U => decide (Minimal {0,1,2,4,5} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers24.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers24.Nodup)]
        decide

  · let J : Finset (Fin 7) := {0,1,2,3,6}
    have hJ : Finset.univ \ ({4,5} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{2,3}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers25.toFinset) (n := 2778)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers25.all (fun U => decide (Minimal {0,1,2,3,6} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers25.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers25.Nodup)]
        decide

  · let J : Finset (Fin 7) := {0,1,2,3,5}
    have hJ : Finset.univ \ ({4,6} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{0,3}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers26.toFinset) (n := 2784)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers26.all (fun U => decide (Minimal {0,1,2,3,5} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers26.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers26.Nodup)]
        decide

  · let J : Finset (Fin 7) := {0,1,2,3,4}
    have hJ : Finset.univ \ ({5,6} : Finset (Fin 7)) = J := by decide
    rw [hJ]
    constructor
    · apply number_eq _ _ (by decide) (by decide)
      · exact ⟨{1,3}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩, by decide⟩
      · decide
    · apply certified_lower (covers27.toFinset) (n := 2820)
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers27.all (fun U => decide (Minimal {0,1,2,3,4} U)) = true) T (List.mem_toFinset.mp hT))
      · intro T hT
        exact of_decide_eq_true (List.all_eq_true.mp
          (by decide : covers27.all (fun U => decide (U.card ≤ 3)) = true) T (List.mem_toFinset.mp hT))
      · rw [List.sum_toFinset _ (by decide : covers27.Nodup)]
        decide
