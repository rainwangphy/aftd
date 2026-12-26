import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSeventhThreePickingBoards
import AFTD.Kb.GameTheoryEconomics.MmsSingleDeletionOrientation
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mms_seventh_two_four_color_regions

Topic: fair_division   Node: 0582f325865f

Provenance: helper lemma. OP-4106, IN-2833. Two-region extension of mms_seventh_three_picking_boards for intersections of two first-player deletions in each class. First-player fallback in the shadow auction for subadditive_one_seventh_mms. See state/campaigns/subadditive_one_seventh_mms/fallback.md and arXiv:2612.31277 §3.

For a monotone winning predicate let D and E be disjoint regions each requiring at least four losing sets to cover. Given three boards whose pairwise unions cover both regions, on at least one of the boards the player can force a win moving second.
-/

set_option maxHeartbeats 1600000
namespace MmsFourthColors
open MmsPicking MmsDenials Finset
variable {α : Type} [DecidableEq α] {W : Finset α → Prop} {A B C D : Finset α}

def four (W : Finset α → Prop) (D : Finset α) :=
  ∀ X Y Z, ¬ W X → ¬ W Y → ¬ W Z → ∃ x ∈ D, x ∉ X ∧ x ∉ Y ∧ x ∉ Z

lemma force (m : Monotone W) (r : four W D) (p : pair D A B)
    (q : pair D B C) (t : pair D C A) (f : α)
    (ha : ¬ play A W true) (hb : ¬ play B W true)
    (hc : ¬ play (C.erase f) W true) (hf : f ∈ D → f ∈ A) : False := by
  let T := C.erase f \ (A ∩ B)
  have n : ∀ x ∈ T, x ∉ A ∨ x ∉ B := by
    simp only [T,mem_sdiff,mem_inter]
    grind
  obtain ⟨P,Q,R,u,v,w,l,h⟩ := tri m _ _ _ f ha hb
    (show ¬ play T W true from fun win => hc (enlarge m sdiff_subset true win)) n
  obtain ⟨x,hx,j,k,b⟩ := r _ _ _ u v w
  have xf : x ≠ f := by
    rintro rfl
    exact j (l (hf hx))
  apply (h x ?_).elim j (fun g => g.elim k b)
  have := p x hx
  have i := q x hx
  have o := t x hx
  simp only [T,mem_sdiff,mem_erase,mem_inter]
  tauto

lemma split (m : Monotone W) (r : four W D)
    (p : pair D A B) (q : pair D B C) (t : pair D C A)
    (lc : ¬ play C W false) : play (A ∩ D) W true ∨ play (B ∩ D) W true := by
  have s : ¬ W ∅ := by
    intro e
    apply lc
    by_cases n : C.Nonempty
    · exact (second n).mpr (fun _ _ => start m (fun _ _ => .inl (m (empty_subset _) e)))
    exact (finish n false).mpr e
  obtain ⟨z,_⟩ := r _ _ _ s s s
  obtain ⟨f,hf⟩ := first_loss m z lc
  have u : pair D (A ∩ D) (B ∩ D) := fun x hx =>
    (p x hx).imp (fun h => mem_inter.mpr ⟨h,hx⟩) (fun h => mem_inter.mpr ⟨h,hx⟩)
  have v : pair D (B ∩ D) C := fun x hx =>
    (q x hx).imp_left (fun h => mem_inter.mpr ⟨h,hx⟩)
  have w : pair D C (A ∩ D) := fun x hx =>
    (t x hx).imp_right (fun h => mem_inter.mpr ⟨h,hx⟩)
  by_contra! d
  by_cases h : f ∈ A ∩ D
  · exact force m r u v w f d.1 d.2 hf (fun _ => h)
  exact force m r (flip u) (flip w) (flip v) f d.2 d.1 hf
    (fun i => (u f i).resolve_left h)

lemma merge {E : Finset α} (m : Monotone W) (dis : Disjoint D E)
    (a : play (A ∩ D) W true) (b : play (A ∩ E) W true) : play A W false := by
  by_cases n : A.Nonempty
  · apply (second n).mpr
    intro x _
    by_cases h : x ∈ D
    · apply enlarge m _ _ b
      intro y hy
      obtain ⟨u,v⟩ := mem_inter.mp hy
      exact mem_erase.mpr ⟨by rintro rfl; exact disjoint_left.mp dis h v,u⟩
    apply enlarge m _ _ a
    intro y hy
    obtain ⟨u,v⟩ := mem_inter.mp hy
    exact mem_erase.mpr ⟨by rintro rfl; exact h v,u⟩
  exact (finish n false).mpr ((finish n true).mp (enlarge m inter_subset_left true a))
end MmsFourthColors

open MmsDenials MmsFourthColors

theorem mms_seventh_two_four_color_regions {α : Type} [DecidableEq α]
    (W : Finset α → Prop) (m : Monotone W) (D E : Finset α)
    (d : ∀ X Y Z, ¬ W X → ¬ W Y → ¬ W Z → ∃ x ∈ D, x ∉ X ∧ x ∉ Y ∧ x ∉ Z)
    (e : ∀ X Y Z, ¬ W X → ¬ W Y → ¬ W Z → ∃ x ∈ E, x ∉ X ∧ x ∉ Y ∧ x ∉ Z)
    (dis : Disjoint D E) (A B C : Finset α)
    (p : ∀ x ∈ D ∪ E, x ∈ A ∨ x ∈ B) (q : ∀ x ∈ D ∪ E, x ∈ B ∨ x ∈ C)
    (t : ∀ x ∈ D ∪ E, x ∈ C ∨ x ∈ A) :
    MmsPicking.play A W false ∨ MmsPicking.play B W false ∨ MmsPicking.play C W false := by
  by_contra! h
  have oneregion (F : Finset α) (r : four W F) (s : F ⊆ D ∪ E) :
      (MmsPicking.play (A ∩ F) W true ∨ MmsPicking.play (B ∩ F) W true) ∧
      (MmsPicking.play (B ∩ F) W true ∨ MmsPicking.play (C ∩ F) W true) ∧
      (MmsPicking.play (C ∩ F) W true ∨ MmsPicking.play (A ∩ F) W true) := by
    have a : pair F A B := fun x hx => p x (s hx)
    have b : pair F B C := fun x hx => q x (s hx)
    have c : pair F C A := fun x hx => t x (s hx)
    exact ⟨MmsFourthColors.split m r a b c h.2.2,MmsFourthColors.split m r b c a h.1,
      MmsFourthColors.split m r c a b h.2.1⟩
  have l := oneregion D d Finset.subset_union_left
  have r := oneregion E e Finset.subset_union_right
  have x := mt (fun z : MmsPicking.play (A ∩ D) W true ∧ MmsPicking.play (A ∩ E) W true =>
    MmsFourthColors.merge m dis z.1 z.2) h.1
  have y := mt (fun z : MmsPicking.play (B ∩ D) W true ∧ MmsPicking.play (B ∩ E) W true =>
    MmsFourthColors.merge m dis z.1 z.2) h.2.1
  have z := mt (fun z : MmsPicking.play (C ∩ D) W true ∧ MmsPicking.play (C ∩ E) W true =>
    MmsFourthColors.merge m dis z.1 z.2) h.2.2
  tauto
