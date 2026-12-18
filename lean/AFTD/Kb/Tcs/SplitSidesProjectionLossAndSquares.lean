import AFTD.Prelude

/-!
# split_sides_projection_loss_and_squares

Topic: combinatorics   Node: 6337bbb1f083

Provenance: helper lemma. OP-3554, a follow-up to the quadratic bound on the problem of arXiv:2612.01710 §6. The forbidden pattern and empty-split convention are those of arXiv:2608.23275 §2. The construction specializes AFTD experiment 60280 to two labels in its short run. Experiments 67448–67450 motivated the six-label description and the lift tests.

For any type with decidable equality, finite family S of finite subsets and distinct labels x,y, let P delete a label from each member and D keep bases omitting a label whose two lifts occur. Write loss for the drop of cardinality on deletion. The y-loss in S plus the number of members of D(P(S,x),y) outside P(D(S,y),x) equals the y-loss after deleting x plus the number of complete squares |D(D(S,y),x)|. Moreover, for every natural k, if the initial y-loss is at least k+4 and the projected y-loss is at most k then the number of squares is at least four plus that same set difference cardinality.
-/

namespace SplitPuncture
open Finset

variable {α : Type} [DecidableEq α]

def del (S : Finset (Finset α)) (x : α) := S.image (fun B => B.erase x)

def face (S : Finset (Finset α)) (x : α) :=
  S.filter fun B => x ∉ B ∧ insert x B ∈ S

lemma mem_face {S : Finset (Finset α)} {x : α} {B : Finset α} :
    B ∈ face S x ↔ B ∈ S ∧ x ∉ B ∧ insert x B ∈ S := mem_filter

lemma mem_del {S : Finset (Finset α)} {x : α} {B : Finset α} :
    B ∈ del S x ↔ x ∉ B ∧ (B ∈ S ∨ insert x B ∈ S) := by
  constructor
  · intro h
    obtain ⟨C,hc,rfl⟩ := mem_image.mp h
    refine ⟨notMem_erase _ _,?_⟩
    by_cases hx : x ∈ C
    · exact Or.inr (by rwa [insert_erase hx])
    · exact Or.inl (by rwa [erase_eq_of_notMem hx])
  · rintro ⟨hx,hb|hb⟩
    · exact mem_image.mpr ⟨B,hb,erase_eq_of_notMem hx⟩
    · exact mem_image.mpr ⟨insert x B,hb,erase_insert hx⟩

lemma partition (S : Finset (Finset α)) (x : α) :
    S.card = (del S x).card + (face S x).card := by
  let L := S.filter (fun B => x ∉ B)
  let H := S.filter (fun B => x ∈ B)
  have d : del S x = L ∪ del H x := by
    ext B
    simp only [mem_del,mem_union,L,H,mem_filter,mem_insert]
    tauto
  have f : face S x = L ∩ del H x := by
    ext B
    simp only [mem_face,mem_del,mem_inter,L,H,mem_filter,mem_insert]
    tauto
  have e : (del H x).card = H.card := by
    apply card_image_of_injOn
    intro B hb C hc h
    exact (insert_erase (mem_filter.mp hb).2).symm.trans
      ((congrArg (insert x) h).trans (insert_erase (mem_filter.mp hc).2))
  rw [d,f,card_union_add_card_inter,e,add_comm]
  exact (card_filter_add_card_filter_not (s := S) (fun B => x ∈ B)).symm

lemma commute (S : Finset (Finset α)) {x y : α} (h : x ≠ y) :
    del (face S y) x ⊆ face (del S x) y := by
  intro B hb
  simp only [mem_face,mem_del,mem_insert,Ne.symm h,h,false_or] at hb ⊢
  rw [insert_comm y x] at hb
  tauto

lemma exact_loss (S : Finset (Finset α)) {x y : α} (h : x ≠ y) :
    (face S y).card + (face (del S x) y \ del (face S y) x).card =
      (face (del S x) y).card + (face (face S y) x).card := by
  have e := commute S h
  rw [card_sdiff_of_subset e,partition (face S y) x]
  have := card_le_card e
  omega
end SplitPuncture

theorem split_sides_projection_loss_and_squares {α : Type} [DecidableEq α]
    (S : Finset (Finset α)) (x y : α) (h : x ≠ y) :
    let D := SplitPuncture.face
    let P := SplitPuncture.del
    S.card - (P S y).card + (D (P S x) y \ P (D S y) x).card =
      (P S x).card - (P (P S x) y).card + (D (D S y) x).card ∧
    ∀ k : ℕ, k + 4 ≤ S.card - (P S y).card →
      (P S x).card - (P (P S x) y).card ≤ k →
      4 + (D (P S x) y \ P (D S y) x).card ≤ (D (D S y) x).card := by
  dsimp only
  have h₀ := SplitPuncture.exact_loss S h
  have h₁ := SplitPuncture.partition S y
  have h₂ := SplitPuncture.partition (SplitPuncture.del S x) y
  constructor
  · omega
  · intro k ha hb
    omega
