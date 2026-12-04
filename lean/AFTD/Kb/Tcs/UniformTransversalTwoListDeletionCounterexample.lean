import AFTD.Prelude
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.UniformTransversalWeightSupportFormula
import AFTD.Kb.Tcs.FinsetTransversalNumberSupportFormula
import AFTD.Kb.Tcs.SevenListFullTransversalProfile
import AFTD.Kb.Tcs.SevenListSingleDeletionWeightBounds
import AFTD.Kb.Tcs.SevenListPairDeletionWeightBounds1
import AFTD.Kb.Tcs.SevenListPairDeletionWeightBounds2
import AFTD.Kb.Tcs.SevenListPairDeletionWeightBounds3
import AFTD.Kb.Tcs.TwoDeletionProfileObstruction
import AFTD.Kb.Tcs.TransversalBaseGtFiveEighths

/-!
# uniform_transversal_two_list_deletion_counterexample

Topic: combinatorics   Node: a417708eb4f6

Provenance: helper lemma. Finite obstruction to a two-list induction toward arXiv:2612.00371, Conjecture 8.2.

There exists a nonempty family of eighteen-element sets on a 60-element ground type for which no deletion of one or two lists satisfies the proposed deficit-scaled inequality.
-/

set_option maxRecDepth 8192
namespace SevenListProfile
theorem removed1 (D : Finset (Fin 7)) (hd : D.card = 1) :
    finset_transversal_number (family (Finset.univ \ D)) = 2 ∧
      (2303:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ D)) := by
  let ds : List (Finset (Fin 7)) := [{0}, {1}, {2}, {3}, {4}, {5}, {6}]
  have he : (Finset.univ : Finset (Fin 7)).powersetCard 1 = ds.toFinset := by decide
  have hm := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ D, hd⟩
  rw [he, List.mem_toFinset] at hm
  simp only [ds, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨(seven_list_single_deletion_weight_bounds.1).1, (by norm_num : (2303:ℝ)/5832 ≤ 2418/5832).trans (seven_list_single_deletion_weight_bounds.1).2⟩
  · exact ⟨(seven_list_single_deletion_weight_bounds.2.1).1, (by norm_num : (2303:ℝ)/5832 ≤ 2303/5832).trans (seven_list_single_deletion_weight_bounds.2.1).2⟩
  · exact ⟨(seven_list_single_deletion_weight_bounds.2.2.1).1, (by norm_num : (2303:ℝ)/5832 ≤ 2418/5832).trans (seven_list_single_deletion_weight_bounds.2.2.1).2⟩
  · exact ⟨(seven_list_single_deletion_weight_bounds.2.2.2.1).1, (by norm_num : (2303:ℝ)/5832 ≤ 2418/5832).trans (seven_list_single_deletion_weight_bounds.2.2.2.1).2⟩
  · exact ⟨(seven_list_single_deletion_weight_bounds.2.2.2.2.1).1, (by norm_num : (2303:ℝ)/5832 ≤ 2418/5832).trans (seven_list_single_deletion_weight_bounds.2.2.2.2.1).2⟩
  · exact ⟨(seven_list_single_deletion_weight_bounds.2.2.2.2.2.1).1, (by norm_num : (2303:ℝ)/5832 ≤ 2418/5832).trans (seven_list_single_deletion_weight_bounds.2.2.2.2.2.1).2⟩
  · exact ⟨(seven_list_single_deletion_weight_bounds.2.2.2.2.2.2).1, (by norm_num : (2303:ℝ)/5832 ≤ 2418/5832).trans (seven_list_single_deletion_weight_bounds.2.2.2.2.2.2).2⟩

theorem removed2 (D : Finset (Fin 7)) (hd : D.card = 2) :
    finset_transversal_number (family (Finset.univ \ D)) = 2 ∧
      (2765:ℝ)/5832 ≤ uniform_minimal_transversal_weight 18 (family (Finset.univ \ D)) := by
  let ds : List (Finset (Fin 7)) := [{0,1}, {0,2}, {0,3}, {0,4}, {0,5}, {0,6}, {1,2}, {1,3}, {1,4}, {1,5}, {1,6}, {2,3}, {2,4}, {2,5}, {2,6}, {3,4}, {3,5}, {3,6}, {4,5}, {4,6}, {5,6}]
  have he : (Finset.univ : Finset (Fin 7)).powersetCard 2 = ds.toFinset := by decide
  have hm := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ D, hd⟩
  rw [he, List.mem_toFinset] at hm
  simp only [ds, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨(seven_list_pair_deletion_weight_bounds_1.1).1, (by norm_num : (2765:ℝ)/5832 ≤ 2765/5832).trans (seven_list_pair_deletion_weight_bounds_1.1).2⟩
  · exact ⟨(seven_list_pair_deletion_weight_bounds_1.2.1).1, (by norm_num : (2765:ℝ)/5832 ≤ 2784/5832).trans (seven_list_pair_deletion_weight_bounds_1.2.1).2⟩
  · exact ⟨(seven_list_pair_deletion_weight_bounds_1.2.2.1).1, (by norm_num : (2765:ℝ)/5832 ≤ 2820/5832).trans (seven_list_pair_deletion_weight_bounds_1.2.2.1).2⟩
  · exact ⟨(seven_list_pair_deletion_weight_bounds_1.2.2.2.1).1, (by norm_num : (2765:ℝ)/5832 ≤ 2778/5832).trans (seven_list_pair_deletion_weight_bounds_1.2.2.2.1).2⟩
  · exact ⟨(seven_list_pair_deletion_weight_bounds_1.2.2.2.2.1).1, (by norm_num : (2765:ℝ)/5832 ≤ 2778/5832).trans (seven_list_pair_deletion_weight_bounds_1.2.2.2.2.1).2⟩
  · exact ⟨(seven_list_pair_deletion_weight_bounds_1.2.2.2.2.2.1).1, (by norm_num : (2765:ℝ)/5832 ≤ 2814/5832).trans (seven_list_pair_deletion_weight_bounds_1.2.2.2.2.2.1).2⟩
  · exact ⟨(seven_list_pair_deletion_weight_bounds_1.2.2.2.2.2.2).1, (by norm_num : (2765:ℝ)/5832 ≤ 2790/5832).trans (seven_list_pair_deletion_weight_bounds_1.2.2.2.2.2.2).2⟩
  · exact ⟨(seven_list_pair_deletion_weight_bounds_2.1).1, (by norm_num : (2765:ℝ)/5832 ≤ 2790/5832).trans (seven_list_pair_deletion_weight_bounds_2.1).2⟩
  · exact ⟨(seven_list_pair_deletion_weight_bounds_2.2.1).1, (by norm_num : (2765:ℝ)/5832 ≤ 2765/5832).trans (seven_list_pair_deletion_weight_bounds_2.2.1).2⟩
  · exact ⟨(seven_list_pair_deletion_weight_bounds_2.2.2.1).1, (by norm_num : (2765:ℝ)/5832 ≤ 2765/5832).trans (seven_list_pair_deletion_weight_bounds_2.2.2.1).2⟩
  · exact ⟨(seven_list_pair_deletion_weight_bounds_2.2.2.2.1).1, (by norm_num : (2765:ℝ)/5832 ≤ 2790/5832).trans (seven_list_pair_deletion_weight_bounds_2.2.2.2.1).2⟩
  · exact ⟨(seven_list_pair_deletion_weight_bounds_2.2.2.2.2.1).1, (by norm_num : (2765:ℝ)/5832 ≤ 2778/5832).trans (seven_list_pair_deletion_weight_bounds_2.2.2.2.2.1).2⟩
  · exact ⟨(seven_list_pair_deletion_weight_bounds_2.2.2.2.2.2.1).1, (by norm_num : (2765:ℝ)/5832 ≤ 2820/5832).trans (seven_list_pair_deletion_weight_bounds_2.2.2.2.2.2.1).2⟩
  · exact ⟨(seven_list_pair_deletion_weight_bounds_2.2.2.2.2.2.2).1, (by norm_num : (2765:ℝ)/5832 ≤ 2814/5832).trans (seven_list_pair_deletion_weight_bounds_2.2.2.2.2.2.2).2⟩
  · exact ⟨(seven_list_pair_deletion_weight_bounds_3.1).1, (by norm_num : (2765:ℝ)/5832 ≤ 2778/5832).trans (seven_list_pair_deletion_weight_bounds_3.1).2⟩
  · exact ⟨(seven_list_pair_deletion_weight_bounds_3.2.1).1, (by norm_num : (2765:ℝ)/5832 ≤ 2814/5832).trans (seven_list_pair_deletion_weight_bounds_3.2.1).2⟩
  · exact ⟨(seven_list_pair_deletion_weight_bounds_3.2.2.1).1, (by norm_num : (2765:ℝ)/5832 ≤ 2784/5832).trans (seven_list_pair_deletion_weight_bounds_3.2.2.1).2⟩
  · exact ⟨(seven_list_pair_deletion_weight_bounds_3.2.2.2.1).1, (by norm_num : (2765:ℝ)/5832 ≤ 2778/5832).trans (seven_list_pair_deletion_weight_bounds_3.2.2.2.1).2⟩
  · exact ⟨(seven_list_pair_deletion_weight_bounds_3.2.2.2.2.1).1, (by norm_num : (2765:ℝ)/5832 ≤ 2778/5832).trans (seven_list_pair_deletion_weight_bounds_3.2.2.2.2.1).2⟩
  · exact ⟨(seven_list_pair_deletion_weight_bounds_3.2.2.2.2.2.1).1, (by norm_num : (2765:ℝ)/5832 ≤ 2784/5832).trans (seven_list_pair_deletion_weight_bounds_3.2.2.2.2.2.1).2⟩
  · exact ⟨(seven_list_pair_deletion_weight_bounds_3.2.2.2.2.2.2).1, (by norm_num : (2765:ℝ)/5832 ≤ 2820/5832).trans (seven_list_pair_deletion_weight_bounds_3.2.2.2.2.2.2).2⟩

theorem row_inj : Function.Injective row := by
  change ∀ a b, row a = row b → a = b
  decide

theorem family_card (J : Finset (Fin 7)) : (family J).card = J.card :=
  Finset.card_image_of_injective J row_inj

theorem pull_deletion {B : Finset (Finset (Fin 10 × Fin 6))} (hB : B ⊆ family Finset.univ) :
    ∃ D : Finset (Fin 7), D.card = B.card ∧ family Finset.univ \ B = family (Finset.univ \ D) := by
  let D := Finset.univ.filter (fun j => row j ∈ B)
  have hD (j : Fin 7) : j ∈ D ↔ row j ∈ B := by simp [D]
  have hi : family D = B := by
    ext E
    constructor
    · rintro h
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      exact (hD j).mp hj
    · intro h
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hB h)
      exact Finset.mem_image.mpr ⟨j, (hD j).mpr h, rfl⟩
  refine ⟨D, (family_card D).symm.trans (congrArg Finset.card hi), ?_⟩
  ext E
  constructor
  · intro h
    obtain ⟨hF,hnot⟩ := Finset.mem_sdiff.mp h
    obtain ⟨j, hj,rfl⟩ := Finset.mem_image.mp hF
    exact Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨hj, fun h => hnot ((hD j).mp h)⟩,rfl⟩
  · intro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hj, hn⟩ := Finset.mem_sdiff.mp hj
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨j,hj,rfl⟩, fun h => hn ((hD j).mpr h)⟩

end SevenListProfile


open SevenListProfile

theorem uniform_transversal_two_list_deletion_counterexample :
    ∃ F : Finset (Finset (Fin 10 × Fin 6)), F.Nonempty ∧ (∀ E ∈ F, E.card = 18) ∧
      ¬ ∃ B : Finset (Finset (Fin 10 × Fin 6)), B ⊆ F ∧ B.Nonempty ∧ B.card ≤ 2 ∧
        ((F \ B).card - finset_transversal_number (F \ B)) ≤ (F.card - finset_transversal_number F) ∧
        (1 - Real.exp (-1)) ^ ((F.card - finset_transversal_number F) -
          ((F \ B).card - finset_transversal_number (F \ B))) *
          uniform_minimal_transversal_weight 18 (F \ B) ≤ uniform_minimal_transversal_weight 18 F := by
  refine ⟨family Finset.univ, ?_, ?_, ?_⟩
  · exact ⟨row 0, Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  · intro E hE
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hE
    exact (by decide : ∀ j : Fin 7, (row j).card = 18) j
  · apply two_deletion_profile_obstruction (1 - Real.exp (-1)) transversal_base_gt_five_eighths
      (uniform_minimal_transversal_weight 18) (fun F => F.card - finset_transversal_number F)
    · rw [family_card, seven_list_full_transversal_profile.1]
      decide
    · exact seven_list_full_transversal_profile.2
    · intro B hB hc
      obtain ⟨D, hd, he⟩ := pull_deletion hB
      have hsize := hd.trans hc
      obtain ⟨hn,hw⟩ := removed1 D hsize
      rw [he]
      refine ⟨?_,hw⟩
      rw [family_card, hn, Finset.card_sdiff_of_subset (Finset.subset_univ D), hsize]
      decide
    · intro B hB hc
      obtain ⟨D, hd, he⟩ := pull_deletion hB
      have hsize := hd.trans hc
      obtain ⟨hn,hw⟩ := removed2 D hsize
      rw [he]
      refine ⟨?_,hw⟩
      rw [family_card, hn, Finset.card_sdiff_of_subset (Finset.subset_univ D), hsize]
      decide
