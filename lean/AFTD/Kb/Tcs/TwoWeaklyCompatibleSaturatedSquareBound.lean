import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.SplitFourLabelTraceCard
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSquareBound
import AFTD.Kb.Tcs.SplitFourLabelExtremalOrder
import AFTD.Kb.Tcs.TwoWeaklyCompatiblePrefixBound
import AFTD.Kb.Tcs.SplitPrefixTraceCount

/-!
# two_weakly_compatible_saturated_square_bound

Topic: combinatorics   Node: 41ec13defa90

Provenance: helper lemma. OP-3554. The forbidden configuration is from arXiv:2612.01710 §2. Uses the puncture method of Appendix A and the AFTD technique note 2026-12-13-op-2807-3 on sharp cardinalities. Combine the extremal order and ordered trace results under equality in the AFTD square bound.

Let n ≥ 8. Let S be a 2-weakly compatible family of sides of Fin n omitting r, and x,y,r distinct labels. If the double deletion derivative at x,y has exactly n−2 members then S has at most (3n²−11n+16)/2 members.
-/

namespace SplitOrder
open Finset SplitPuncture SplitFour
variable {n : ℕ} {S : Finset (Finset (Fin n))} {x y r : Fin n}

lemma normalized (hs : split_sides_two_weakly_compatible S) (y : Fin n) :
    split_sides_two_weakly_compatible (S.image (turn univ y)) := by
  rintro ⟨i,j,V,ij,iv,jv,p,h⟩
  apply hs
  refine ⟨i,j,V,ij,iv,jv,p,?_⟩
  intro k hk
  obtain ⟨A,ha,t,u⟩ := h k hk
  obtain ⟨B,hB,rfl⟩ := mem_image.mp ha
  refine ⟨B,hB,?_⟩
  by_cases e : y ∈ B <;> simpa only [turn,e,if_true,if_false,mem_sdiff,mem_univ,true_and,
    not_iff_not] using And.intro t u

lemma miss (S : Finset (Finset (Fin n))) (y : Fin n) :
    ∀ B ∈ S.image (turn univ y), y ∉ B := by
  intro B hb
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hb
  by_cases e : y ∈ A <;> simp [turn,e]

lemma univ_diff (B : Finset (Fin n)) : univ \ B = Bᶜ := by ext; simp

lemma lifts (xy : x ≠ y) {A : Finset (Fin n)} (h : A ∈ face (face S x) y) :
    let T := S.image (turn univ y)
    let I := T.filter fun B => x ∉ B
    let W := (T.filter fun B => x ∈ B).image fun B => B.erase x
    (A ∈ I ∧ rest x y \ A ∈ I) ∧ (A ∈ W ∧ rest x y \ A ∈ W) := by
  dsimp only
  obtain ⟨low,ya,high⟩ := mem_face.mp h
  obtain ⟨s,xa,u⟩ := mem_face.mp low
  obtain ⟨v,_,w⟩ := mem_face.mp high
  have e : turn univ y (insert x (insert y A)) = rest x y \ A := by
    ext i
    simp [turn,rest_mem,and_comm,and_left_comm,and_assoc]
  have f : turn univ y (insert y A) = insert x (rest x y \ A) := by
    ext i
    by_cases h : i = x
    · subst i; simp [turn,xy,xa]
    simp [turn,rest_mem,h]
  have z : x ∉ rest x y \ A := by simp [rest_mem]
  refine ⟨⟨mem_filter.mpr ⟨mem_image.mpr ⟨A,s,by simp [turn,ya]⟩,xa⟩,
    mem_filter.mpr ⟨mem_image.mpr ⟨_,w,e⟩,z⟩⟩,?_,?_⟩
  · exact mem_image.mpr ⟨insert x A,mem_filter.mpr
      ⟨mem_image.mpr ⟨_,u,by simp [turn,ya,xy.symm]⟩,mem_insert_self _ _⟩,erase_insert xa⟩
  · exact mem_image.mpr ⟨insert x (rest x y \ A),mem_filter.mpr
      ⟨mem_image.mpr ⟨_,v,f⟩,mem_insert_self _ _⟩,erase_insert z⟩

lemma size_rest (xy : x ≠ y) : (rest x y).card = n - 2 := by
  unfold rest
  rw [card_erase_of_mem (by simp [xy.symm]),card_erase_of_mem (mem_univ _)]
  simp; omega

end SplitOrder

theorem two_weakly_compatible_saturated_square_bound {n : ℕ} (hn : 8 ≤ n)
    (S : Finset (Finset (Fin n))) (hs : split_sides_two_weakly_compatible S)
    (x y r : Fin n) (xy : x ≠ y) (rx : r ≠ x) (ry : r ≠ y) (hr : ∀ B ∈ S, r ∉ B)
    (sat : (SplitPuncture.face (SplitPuncture.face S x) y).card = n - 2) :
    S.card ≤ (3*n^2 - 11*n + 16)/2 := by
  open Finset SplitOrder SplitFour SplitPuncture in
    have c := size_rest xy
    have h : Dense (rest x y) (face (face S x) y) r :=
      ⟨by omega,rest_mem.mpr ⟨rx,ry⟩,fun B b => hr _ (mem_face.mp (mem_face.mp b).1).1,
        fun _ b => outside b,necessary hs xy,sat.trans c.symm⟩
    obtain ⟨o,ord⟩ := h.order
    have k := @SplitPrefix.pref_bound n o (by omega) (S.image (turn univ y)) x y xy
      (miss _ _) (normalized hs _) (rest x y) rfl
      (ord _ (fun _ a => (lifts xy a).1)) (ord _ (fun _ a => (lifts xy a).2))
    rwa [turn_inj (fun _ _ => subset_univ _) hr (mem_univ _) y] at k
