import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiSingleStretchWindow
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiSparseHookDifference
import AFTD.Kb.Tcs.BonsaiOrderedPacketPoleSpacing

/-!
# bonsai_spine_high_span

Topic: combinatorics   Node: f27d3bfa14dc

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2536. Two long gaps isolate the part of the data involving the whole middle product.

Follow an ancestor order on Fin n along an upper path with side forest list l to a remaining forest U. Assume U starts with r single-root additions with no sides. From U follow a path with sides q to W, and from W make r single-root removals with no sides to T. Then the data polynomial minus top of the reversed upper list times the outer variable to power length(q)+r+1 times the sample form of the union of all sides in q times the body of T has outer degree at most n−r+2.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace BonsaiFull
open Finset Polynomial BonsaiLeaf BonsaiLong
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
variable {n : ℕ} {A : Fin n → Fin n → Prop} {U V W : Finset (Fin n)}
    {l : List (Finset (Fin n))}

inductive Walk (A : Fin n → Fin n → Prop) :
    Finset (Fin n) → Finset (Fin n) → List (Finset (Fin n)) → Prop
  | nil (W : Finset (Fin n)) : Walk A W W []
  | cons {U V W G : Finset (Fin n)} {x : Fin n} {l : List (Finset (Fin n))}
      (hx : x ∈ U) (rt : ∀ y ∈ U, A x y) (un : U.erase x = V ∪ G)
      (a : apart A V G) (d : Disjoint V G) (t : Walk A V W l) : Walk A U W (G::l)

def sides (l : List (Finset (Fin n))) : Finset (Fin n) :=
  l.foldr (fun G T => T ∪ G) ∅

lemma sides_sub (w : Walk A U W l) : sides l ⊆ U := by
  induction w with
  | nil => exact empty_subset _
  | @cons U V W G x l hx rt un a d t ih =>
    change sides l ∪ G ⊆ U
    have e : V ∪ G ⊆ U := by rw [←un]; exact erase_subset _ _
    exact (union_subset_union ih (Subset.rfl : G ⊆ G)).trans e

lemma walkSize (w : Walk A U W l) : U.card = W.card + width l := by
  induction w with
  | nil => simp [width,sizeL]
  | @cons U V W G x l hx rt un a d t ih =>
    have e := card_erase_add_one hx
    rw [un, card_union_of_disjoint d] at e
    simp only [width,sizeL,List.length_cons,List.map_cons,List.sum_cons] at ih ⊢
    omega

lemma width_rev (l : List (Finset (Fin n))) : width l.reverse = width l := by
  simp [width,sizeL,List.sum_reverse]

end
end BonsaiFull

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BonsaiFull
open Finset Polynomial BonsaiLeaf BonsaiLong
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

variable {n K : ℕ} {A : Fin n → Fin n → Prop} {U V W G : Finset (Fin n)}
    {l : List (Finset (Fin n))} {x : Fin n}

lemma headStep (ha : is_bonsai_ancestor_order A) (hx : x ∈ U) (rt : ∀ y ∈ U, A x y)
    (un : U.erase x = V ∪ G) (a : apart A V G) (d : Disjoint V G)
    (c : width (l ++ [G]) ≤ K)
    (h : (body A V - mulL A l * body A W).natDegree ≤ width l ∧
      (data A V - X * top A l * body A W).natDegree ≤ K+2) :
    (body A U - mulL A (l ++ [G]) * body A W).natDegree ≤ width (l ++ [G]) ∧
    (data A U - X * top A (l ++ [G]) * body A W).natDegree ≤ K+2 := by
  have w := widthMore l G
  have f : (body A U - mulL A (l ++ [G]) * body A W).natDegree ≤ width (l ++ [G]) := by
    have b : body A U - mulL A (l ++ [G]) * body A W =
        X * (form A G * (body A V - mulL A l * body A W) +
          residue V.card * (blank G.card - form A G)) := by
      rw [appendBody ha hx rt un a d,mulMore]
      ring
    rw [b,w]
    have q := (fd ha G).2.le
    have p := natDegree_mul_le_of_le q h.1
    have z : (residue V.card * (blank G.card - form A G)).natDegree ≤ G.card := by
      apply natDegree_mul_le.trans
      rw [residue,natDegree_C,zero_add]
      exact subDeg (by simp [blank]) q
    exact (natDegree_mul_le_of_le (natDegree_X_le (R:=Base))
      (plusDeg p (z.trans (by omega)))).trans (by omega)
  refine ⟨f,?_⟩
  have b : data A U - X * top A (l ++ [G]) * body A W =
      (X-1) * (body A U - mulL A (l ++ [G]) * body A W) - (X-1)^2 * blank U.card +
      blank G.card * (data A V - X * top A l * body A W) + blank V.card * data A G := by
    rw [appendData ha hx rt un a d,topMore,mulMore]
    ring
  rw [b]
  exact plusDeg (plusDeg
    (subDeg ((natDegree_mul_le_of_le yd.le f).trans (by omega))
      ((errorTwo U.card).trans (by omega))) (blankMul _ h.2))
    ((blankMul _ (dd A G)).trans (by omega))

lemma headBounds (ha : is_bonsai_ancestor_order A) (w : Walk A U W l) :
    width l.reverse ≤ K → (data A W - X * body A W).natDegree ≤ K+2 →
    (body A U - mulL A l.reverse * body A W).natDegree ≤ width l.reverse ∧
    (data A U - X * top A l.reverse * body A W).natDegree ≤ K+2 := by
  induction w with
  | nil W =>
    intro _ e
    refine ⟨by simp [mulL],?_⟩
    simp only [List.reverse_nil,top,BonsaiRun.empty,sizeL,List.map_nil,List.sum_nil,
      blank,pow_zero,map_one,mul_zero,zero_add,mul_one]
    exact e
  | cons hx rt un a d t ih =>
    simp only [List.reverse_cons]
    intro c e
    exact headStep ha hx rt un a d c (ih (by rw [widthMore] at c; omega) e)

lemma headBound (ha : is_bonsai_ancestor_order A) (w : Walk A U W l)
    (c : width l.reverse ≤ K) (e : (data A W - X * body A W).natDegree ≤ K+2) :
    (data A U - X * top A l.reverse * body A W).natDegree ≤ K+2 :=
  (headBounds ha w c e).2

end
end BonsaiFull

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace BonsaiFull
open Finset Polynomial BonsaiLeaf BonsaiLong
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000

lemma midBound {n : ℕ} {A : Fin n → Fin n → Prop} {U W : Finset (Fin n)}
    {l : List (Finset (Fin n))} (ha : is_bonsai_ancestor_order A)
    (w : Walk A U W l) :
    (body A U - X^l.length * form A (sides l) * body A W).natDegree ≤ width l := by
  induction w with
  | nil => simp [sides, BonsaiLeaf.empty]
  | @cons U V W G x l hx rt un a d t ih =>
    have ap : apart A (sides l) G :=
      fun y hy z hz => a y (sides_sub t hy) z hz
    have dj : Disjoint (sides l) G := d.mono_left (sides_sub t)
    have f : form A (sides (G::l)) = form A (sides l) * form A G :=
      mul_form ap dj
    have step : body A U - X^(G::l).length * form A (sides (G::l)) * body A W =
        X * (form A G * (body A V - X^l.length * form A (sides l) * body A W) +
          residue V.card * (blank G.card - form A G)) := by
      rw [appendBody ha hx rt un a d, f, List.length_cons, pow_succ]
      ring
    have hw : width (G::l) = width l + G.card + 1 := by
      simp only [width, sizeL, List.length_cons, List.map_cons, List.sum_cons]
      omega
    have q := (fd ha G).2.le
    have p := natDegree_mul_le_of_le q ih
    have z : (residue V.card * (blank G.card - form A G)).natDegree ≤ G.card := by
      apply natDegree_mul_le.trans
      rw [residue, natDegree_C, zero_add]
      exact subDeg (by simp [blank]) q
    rw [step, hw]
    exact (natDegree_mul_le_of_le (natDegree_X_le (R := Base))
      (plusDeg p (z.trans (by omega)))).trans (by omega)

lemma topMulDeg {n : ℕ} (A : Fin n → Fin n → Prop) (ha : is_bonsai_ancestor_order A)
    (l : List (Finset (Fin n))) :
    (top A l).natDegree ≤ width l ∧ (mulL A l).natDegree ≤ width l := by
  induction l using List.reverseRecOn with
  | nil => simp [top, BonsaiRun.empty, mulL, width, sizeL, blank]
  | append_singleton l G ih =>
    have p := natDegree_mul_le_of_le ih.2 (fd ha G).2.le
    rw [topMore, mulMore, widthMore]
    refine ⟨plusDeg ?_ ?_, ?_⟩
    · exact (blankMul G.card ih.1).trans (by omega)
    · exact (natDegree_mul_le_of_le yd.le p).trans (by omega)
    · exact (natDegree_mul_le_of_le (natDegree_X_le (R := Base)) p).trans (by omega)

lemma topDeg {n : ℕ} (A : Fin n → Fin n → Prop) (ha : is_bonsai_ancestor_order A)
    (l : List (Finset (Fin n))) : (top A l).natDegree ≤ width l :=
  (topMulDeg A ha l).1

end
end BonsaiFull

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace BonsaiFull
open Polynomial Finset BonsaiLeaf BonsaiLong
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {n : ℕ} {A : Fin n → Fin n → Prop} {U W : Finset (Fin n)}

lemma pure (ha : is_bonsai_ancestor_order A) (r : ℕ)
    (w : Walk A U W (List.replicate r ∅)) :
    U.card = W.card + r ∧ body A U = X^r * body A W ∧
    (data A U - X * body A U).natDegree ≤ W.card+2 := by
  induction r generalizing U with
  | zero =>
    rw [List.replicate_zero] at w
    cases w
    simp only [pow_zero,one_mul,Nat.add_zero,true_and]
    exact subDeg (dd _ _) ((natDegree_mul_le_of_le (natDegree_X_le (R:=Base))
      (bd ha _)).trans (by omega))
  | succ r ih =>
    rw [List.replicate_succ] at w
    cases w with
    | @cons _ V _ _ x _ hx rt un a d t =>
      obtain ⟨sz,b,deg⟩ := ih t
      rw [union_empty] at un
      have c := card_erase_add_one hx
      rw [un] at c
      obtain ⟨e,f⟩ := doRoot ha hx rt
      rw [un] at e f
      refine ⟨by omega,by rw [e,b,pow_succ',mul_assoc],?_⟩
      have k : data A U - X * body A U =
          (data A V - X * body A V) - (X-1)^2 * blank U.card := by
        rw [f,e]
        ring
      rw [k]
      exact subDeg deg ((errorTwo U.card).trans (by omega))

end
end BonsaiFull

set_option maxHeartbeats 1000000 in
open Polynomial Finset BonsaiLeaf BonsaiLong BonsaiFull in
theorem bonsai_spine_high_span {n r : ℕ} {A : Fin n → Fin n → Prop}
    {U V W T : Finset (Fin n)} {l q : List (Finset (Fin n))}
    (ha : is_bonsai_ancestor_order A)
    (head : Walk A univ U l) (left : Walk A U V (List.replicate r ∅))
    (mid : Walk A U W q) (right : Walk A W T (List.replicate r ∅)) :
    (data A univ - top A l.reverse *
      (X^(q.length+r+1) * form A (sides q) * body A T)).natDegree ≤ n-r+2 := by
  obtain ⟨sz,_,dep⟩ := pure ha r left
  obtain ⟨et,bt,_⟩ := pure ha r right
  have a := walkSize head
  have b := walkSize mid
  rw [card_univ,Fintype.card_fin] at a
  have eq := width_rev l
  have h := headBound (K:=n-r) ha head (by omega) (dep.trans (by omega))
  have u := midBound ha mid
  rw [bt] at u
  have d := natDegree_mul_le_of_le (natDegree_mul_le_of_le
    (natDegree_X_le (R:=Base)) (topDeg A ha l.reverse)) u
  have e : data A univ - top A l.reverse *
      (X^(q.length+r+1) * form A (sides q) * body A T) =
      (data A univ - X * top A l.reverse * body A U) +
      X * top A l.reverse * (body A U - X^q.length * form A (sides q) *
        (X^r * body A T)) := by
    rw [pow_succ,pow_add]
    ring
  rw [e]
  exact plusDeg h (d.trans (by omega))
