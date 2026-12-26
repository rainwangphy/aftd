import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mms_slot_loss_obstruction

Topic: fair_division   Node: 7033711bf344

Provenance: helper lemma. OP-4106, IN-2760, a limit of the abstract loss condition in mms_box_escape at 2(n−1) equiprobable actions. This is not an instance of cut predicates.

For any positive k there are loss predicates on profiles of k+1 players choosing a slot in Fin k and a Boolean. Each player has at most t possible losing actions against rival menus totaling t entries. Nevertheless every profile has a losing player.
-/

set_option maxHeartbeats 700000

open Finset in
theorem mms_slot_loss_obstruction (k : ℕ) (_hk : 0 < k) :
    ∃ B : Fin (k+1) → (Fin (k+1) → Fin k × Bool) → Prop,
    (∀ i (U : Fin (k+1) → Finset (Fin k × Bool)),
      ∃ D : Finset (Fin k × Bool), D.card ≤ ∑ j ∈ univ.erase i, (U j).card ∧
        ∀ y, B i y → (∀ j, j ≠ i → y j ∈ U j) → y i ∈ D) ∧
    (∀ y, ∃ i, B i y) := by
  classical
  let f (i j : Fin (k+1)) (a : Fin k × Bool) := if i < j then a else (a.1,!a.2)
  refine ⟨fun i y => ∃ j, j ≠ i ∧ y i = f i j (y j), fun i U => ?_, fun y => ?_⟩
  · refine ⟨(univ.erase i).biUnion fun j => (U j).image (f i j),?_,?_⟩
    · exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
    · rintro y ⟨j,ne,e⟩ h
      exact mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ne,mem_univ _⟩,mem_image.mpr ⟨_,h j ne,e.symm⟩⟩
  · obtain ⟨i,j,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i => (y i).1) (by simp)
    have either (a b : Fin (k+1)) (lt : a < b) (eq : (y a).1 = (y b).1) :
        ∃ u v, v ≠ u ∧ y u = f u v (y v) := by
      by_cases e : (y a).2 = (y b).2
      · exact ⟨a,b,lt.ne',by rw [show f a b (y b) = y b from if_pos lt]; exact Prod.ext eq e⟩
      refine ⟨b,a,lt.ne,?_⟩
      unfold f
      rw [if_neg lt.not_gt]
      refine Prod.ext eq.symm ?_
      change (y b).2 = !(y a).2
      cases ea : (y a).2 <;> cases eb : (y b).2 <;> simp_all
    rcases lt_or_gt_of_ne ne with h|h
    · exact either i j h same
    · exact either j i h same.symm
