import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTwiceOrderAnticode
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_seven_order_sharp

Topic: combinatorics   Node: 640b4fd7c36d

Provenance: helper lemma. OP-4544, IN-4064. Conjecture 1 of arXiv:2403.02276 for common length three and Section 6 of arXiv:2612.40620. Auxiliary step toward ulam_three_anticode. See state/campaigns/ulam_three_anticode/seven-orders.md. The auxiliary statement is not asserted by those papers.

There exists a family F of 17 permutations of five labels satisfying UBound.Anti F 2 such that, for every four-label set Q and every G contained in F with at most seven different orders on Q, G has size at most fourteen.
-/

open Finset UBound UPoint
namespace USevenBall
abbrev V := Fin 5
def row (f g : V → V) (h : ∀ i, g (f i) = i) (k : ∀ i, f (g i) = i) : Word 5 :=
  ⟨f,g,h,k⟩
def B : Fam 5 := [
  row ![0,1,2,3,4] ![0,1,2,3,4] (by decide) (by decide),
  row ![0,1,2,4,3] ![0,1,2,4,3] (by decide) (by decide),
  row ![0,1,3,2,4] ![0,1,3,2,4] (by decide) (by decide),
  row ![0,1,4,2,3] ![0,1,3,4,2] (by decide) (by decide),
  row ![0,1,4,3,2] ![0,1,4,3,2] (by decide) (by decide),
  row ![0,2,1,4,3] ![0,2,1,4,3] (by decide) (by decide),
  row ![0,2,4,1,3] ![0,3,1,4,2] (by decide) (by decide),
  row ![0,2,4,3,1] ![0,4,1,3,2] (by decide) (by decide),
  row ![0,3,1,2,4] ![0,2,3,1,4] (by decide) (by decide),
  row ![0,4,1,2,3] ![0,2,3,4,1] (by decide) (by decide),
  row ![1,0,2,4,3] ![1,0,2,4,3] (by decide) (by decide),
  row ![1,2,0,4,3] ![2,0,1,4,3] (by decide) (by decide),
  row ![1,2,4,0,3] ![3,0,1,4,2] (by decide) (by decide),
  row ![1,2,4,3,0] ![4,0,1,3,2] (by decide) (by decide),
  row ![2,0,1,4,3] ![1,2,0,4,3] (by decide) (by decide),
  row ![3,0,1,2,4] ![1,2,3,0,4] (by decide) (by decide),
  row ![4,0,1,2,3] ![1,2,3,4,0] (by decide) (by decide)].toFinset

set_option maxRecDepth 3200
set_option maxHeartbeats 300000
def center : Word 5 := row ![0,1,2,4,3] ![0,1,2,4,3] (by decide) (by decide)
lemma sz : B.card = 17 := by decide +kernel

lemma near : ∀ b ∈ B, ∃ i : Fin 5, Same b center (univ.erase i) := by
  unfold Same
  decide +kernel

lemma anti : Anti B 2 := by
  have r (a : Word 5) (ha : a ∈ B) : UBound.dist a center univ ≤ 1 := by
    obtain ⟨i,hi⟩ := near a ha
    have le := dist_le (S:=univ) (U:={i}) (a:=a) (b:=center) (by simpa [sdiff_singleton_eq_erase] using hi)
    simpa using le
  intro a ha b hb
  have h := UBound.dist_triangle a center b univ
  rw [UBound.dist_symm center b,dist_univ a b] at h
  have l := r a ha
  have k := r b hb
  omega

def comparisons (i : V) (w : Word 5) (x y : V) : Bool :=
  decide (x ≠ i ∧ y ≠ i ∧ pos w x < pos w y)

lemma ten (i : Fin 5) : (B.image (comparisons i)).card = 10 := by
  fin_cases i <;> decide +kernel

lemma smaller (i : Fin 5) (G : Fam 5) :
    (G.image (comparisons i)).card ≤ (G.image (fun w => UPoint.read w (univ.erase i))).card := by
  let f := comparisons i
  have hit (u) (h : u ∈ G.image f) : ∃ w ∈ G, f w = u := mem_image.mp h
  choose! w hw he using hit
  apply card_le_card_of_injOn (fun u => UPoint.read (w u) (univ.erase i))
  · exact fun u hu => mem_image_of_mem _ (hw _ hu)
  intro u hu v hv e
  have h := same_read e
  rw [← he u hu,← he v hv]
  funext x y
  by_cases hx : x = i
  · simp [f,comparisons,hx]
  by_cases hy : y = i
  · simp [f,comparisons,hy]
  have k := h x (by simp [hx]) y (by simp [hy])
  simp [f,comparisons,k]

end USevenBall
open USevenBall

lemma ulam_seven_order_sharp_card_image_diff_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (G B : Finset α) (hGB : G ⊆ B) :
    B.card - G.card ≥ (B.image f).card - (G.image f).card := by
  have : (B.image f) \ (G.image f) ⊆ (B \ G).image f := by
    intro y hy
    simp only [mem_sdiff, mem_image] at hy ⊢
    obtain ⟨⟨b, hb, rfl⟩, hny⟩ := hy
    refine ⟨b, ⟨hb, fun hbG => hny ⟨b, hbG, rfl⟩⟩, rfl⟩
  have h1 : ((B.image f) \ (G.image f)).card ≤ ((B \ G).image f).card := card_le_card this
  have h2 : ((B \ G).image f).card ≤ (B \ G).card := card_image_le
  have h3 : ((B.image f) \ (G.image f)).card = (B.image f).card - (G.image f).card := by
    rw [card_sdiff_of_subset (image_subset_image hGB)]
  have h4 : (B \ G).card = B.card - G.card := card_sdiff_of_subset hGB
  omega

theorem ulam_seven_order_sharp :
    ∃ F : Fam 5, F.card = 17 ∧ Anti F 2 ∧
      ∀ Q : Pool 5, Q.card = 4 → ∀ G ⊆ F,
        (G.image (fun a => UPoint.read a Q)).card ≤ 7 → G.card ≤ 14 := by
  refine ⟨B, sz, anti, ?_⟩
  intro Q hQ G hGB hG
  have : (univ \ Q).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ Q)]
    simp [hQ]
  obtain ⟨i, hi⟩ := card_eq_one.mp this
  have hQi : Q = univ.erase i := by
    ext x
    simp only [mem_erase, mem_univ, and_true]
    constructor
    · intro hx
      rintro rfl
      have : x ∈ univ \ Q := by simp [hi]
      simp [hx] at this
    · intro hx
      by_contra hc
      have : x ∈ univ \ Q := by simp [hc]
      rw [hi] at this
      simp at this
      exact hx this
  have hG_read : (G.image (fun a => UPoint.read a (univ.erase i))).card ≤ 7 := by
    rwa [← hQi]
  have hG_comp : (G.image (comparisons i)).card ≤ 7 :=
    (USevenBall.smaller i G).trans hG_read
  have hB_comp : (B.image (comparisons i)).card = 10 := ten i
  have h_diff := ulam_seven_order_sharp_card_image_diff_le (comparisons i) G B hGB
  rw [sz, hB_comp] at h_diff
  have : G.card ≤ B.card := card_le_card hGB
  rw [sz] at this
  omega
