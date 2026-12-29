import AFTD.Prelude
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiSpineHighSpan
import AFTD.Kb.Tcs.BonsaiSingleStretchWindow
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.BonsaiSpineScatteredWindow
import AFTD.Kb.Tcs.BonsaiSparseHookDifference

/-!
# bonsai_spine_group_expansion

Topic: combinatorics   Node: ca0f3f20189f

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-3381. Step toward bonsai_spine_defect_recognition in the bounded path defect argument.

A walk removes a root of the current forest at each step and puts aside a side forest disjoint from and incomparable with the continuation. Its length is the number of steps. Let A be a rooted ancestor order on Fin n. Suppose a walk from U to a terminal forest T of size at most K is given by a list of pairs (h,q), each encoding h empty sides followed by the list q of width at most K. Width is length plus total side size. Use X for the inner variable, Y for the outer, and F for the usual sample form. On a list q let M be the product of YF(G) over the sides G. Define R and L as zero on the empty list, R(G::q)=Y(F(G)R(q)+(X−1)X^width(q)(X^|G|−F(G))) and L(G::q)=Y(X^|G|−F(G))M(q)+X^|G| L(q). Initialize transmit and pairs on the empty sequence by body(T) and zero. For an initial (h,q) and a tail encoding width w with values t,p put transmit=Y^h(M(q)t+X^(|T|+w)R(q)) and pairs=L(q)t+X^(total side size of q)p. Then body(U) equals transmit and data(U)−(Y·transmit+pairs) has Y-degree at most K+2. Here body(U)=(Y−X)F(U)+(X−1)X^|U| and data(U)=(Y−X)(Y−1)H(U) with H the common ancestor weighted sample form.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace BonsaiGaps
open Polynomial Finset BonsaiLeaf BonsaiLong BonsaiFull
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {n : ℕ} {A : Fin n → Fin n → Prop} {U V W T : Finset (Fin n)}
    {l : List (Finset (Fin n))}

def born (A : Fin n → Fin n → Prop) : List (Finset (Fin n)) → Plane
  | [] => 0
  | G::l => X * (form A G * born A l +
        residue (width l) * (blank G.card - form A G))

def left (A : Fin n → Fin n → Prop) : List (Finset (Fin n)) → Plane
  | [] => 0
  | G::l => X * (blank G.card - form A G) * mulL A l + blank G.card * left A l

def extra (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :=
  data A U - X * body A U

lemma more (G : Finset (Fin n)) : width (G::l) = 1 + G.card + width l := by
  simp only [width,sizeL,List.length_cons,List.map_cons,List.sum_cons]
  omega

lemma bornDeg (ha : is_bonsai_ancestor_order A) (l : List (Finset (Fin n))) :
    (born A l).natDegree ≤ width l := by
  induction l with
  | nil => simp [born]
  | cons G l ih =>
    rw [born, more, add_assoc]
    have fg := (fd ha G).2.le
    refine natDegree_mul_le_of_le (natDegree_X_le (R:=Base)) (plusDeg
      (natDegree_mul_le_of_le fg ih) ?_)
    apply natDegree_mul_le.trans
    rw [residue, natDegree_C, zero_add]
    exact (subDeg (by simp [blank]) fg).trans (by omega)

lemma partBody (ha : is_bonsai_ancestor_order A) (w : Walk A U W l) :
    body A U = mulL A l * body A W + blank W.card * born A l := by
  induction w with
  | nil => simp [mulL,born]
  | @cons U V W G x l hx rt un a d t ih =>
    have r : residue V.card = blank W.card * residue (width l) := by
      rw [walkSize t]
      simp only [blank,residue,pow_add,map_mul]
      ring
    have m : mulL A (G::l) = X * form A G * mulL A l := rfl
    rw [appendBody ha hx rt un a d,ih,r,born,m]
    ring

lemma groupBound (ha : is_bonsai_ancestor_order A) (w : Walk A U W l) :
    (extra A U - (left A l * body A W + blank (sizeL l) * extra A W)).natDegree ≤
      width l + 2 := by
  induction w with
  | nil => simp [left, sizeL, blank]
  | @cons U V W G x l hx rt un a d t ih =>
    let b := blank G.card - form A G
    have eq : blank (sizeL (G::l)) = blank G.card * blank (sizeL l) := by
      simp only [sizeL,List.map_cons,List.sum_cons,blank,pow_add,map_mul]
    have step : extra A U =
        X * b * (body A V - residue V.card) + blank G.card * extra A V +
          (blank V.card * data A G - (X-1)^2 * blank U.card) := by
      unfold extra b
      rw [appendData ha hx rt un a d,appendBody ha hx rt un a d]
      ring
    have e : extra A U - (left A (G::l) * body A W + blank (sizeL (G::l)) * extra A W) =
        X * b * (blank W.card * born A l - residue V.card) +
        blank G.card * (extra A V - (left A l * body A W + blank (sizeL l) * extra A W)) +
        (blank V.card * data A G - (X-1)^2 * blank U.card) := by
      rw [step, partBody ha t,eq,left]
      unfold b
      ring
    have hb : b.natDegree ≤ G.card := subDeg (by simp [blank]) (fd ha G).2.le
    have hv : (residue V.card).natDegree ≤ width l := by rw [residue,natDegree_C]; exact Nat.zero_le _
    rw [e,more]
    apply plusDeg
    · refine plusDeg ?_ ((blankMul G.card ih).trans (by omega))
      exact (natDegree_mul_le_of_le
        (natDegree_mul_le_of_le (natDegree_X_le (R:=Base)) hb)
        (subDeg (blankMul W.card (bornDeg ha l)) hv)).trans (by omega)
    exact subDeg ((blankMul V.card (dd A G)).trans (by omega))
      ((errorTwo U.card).trans (by omega))

lemma emptyGap (ha : is_bonsai_ancestor_order A) (h : ℕ)
    (w : Walk A U W (List.replicate h ∅)) :
    body A U = X^h * body A W ∧ (extra A U - extra A W).natDegree ≤ 2 := by
  induction h generalizing U with
  | zero =>
    rw [List.replicate_zero] at w
    cases w
    simp
  | succ h ih =>
    rw [List.replicate_succ] at w
    cases w with
    | @cons U V W G x l hx rt un a d t =>
      obtain ⟨e,r⟩ := ih t
      rw [union_empty] at un
      obtain ⟨p,q⟩ := doRoot ha hx rt
      rw [un] at p q
      refine ⟨by rw [p,e,pow_succ',mul_assoc],?_⟩
      have eq : extra A U - extra A W = (extra A V - extra A W) -
          (X-1)^2 * blank U.card := by
        unfold extra
        rw [q,p]
        ring
      rw [eq]
      exact subDeg r (errorTwo U.card)

lemma cutWalk (p q : List (Finset (Fin n))) (w : Walk A U W (p++q)) :
    ∃ V, Walk A U V p ∧ Walk A V W q := by
  induction p generalizing U with
  | nil => exact ⟨U,.nil _,w⟩
  | cons G p ih =>
    rw [List.cons_append] at w
    cases w with
    | cons hx rt un a d t =>
      obtain ⟨V,b,c⟩ := ih t
      exact ⟨V,.cons hx rt un a d b,c⟩


abbrev Chunk (n : ℕ) := ℕ × List (Finset (Fin n))

def expand : List (Chunk n) → List (Finset (Fin n))
  | [] => []
  | (h,q)::gs => List.replicate h ∅ ++ (q ++ expand gs)

def transmit (A : Fin n → Fin n → Prop) (T : Finset (Fin n)) : List (Chunk n) → Plane
  | [] => body A T
  | (h,q)::gs => X^h * (mulL A q * transmit A T gs +
          blank (T.card + width (expand gs)) * born A q)

def pairs (A : Fin n → Fin n → Prop) (T : Finset (Fin n)) : List (Chunk n) → Plane
  | [] => 0
  | (_,q)::gs => left A q * transmit A T gs + blank (sizeL q) * pairs A T gs

lemma evalGroups (ha : is_bonsai_ancestor_order A) {K : ℕ} (ht : T.card ≤ K)
    (gs : List (Chunk n)) (lim : ∀ g ∈ gs, width g.2 ≤ K)
    (w : Walk A U T (expand gs)) :
    body A U = transmit A T gs ∧ (extra A U - pairs A T gs).natDegree ≤ K+2 := by
  induction gs generalizing U with
  | nil =>
    rw [expand] at w
    cases w
    simp only [transmit,pairs,sub_zero,true_and]
    unfold extra
    exact subDeg ((dd A T).trans (by omega))
      ((natDegree_mul_le_of_le (natDegree_X_le (R:=Base)) (bd ha T)).trans (by omega))
  | cons head gs ih =>
    rcases head with ⟨h,q⟩
    rw [expand] at w
    obtain ⟨V,pre,v⟩ := cutWalk _ _ w
    obtain ⟨W,here,tail⟩ := cutWalk _ _ v
    obtain ⟨f,d⟩ := ih (fun g hg => lim g (List.mem_cons_of_mem _ hg)) tail
    obtain ⟨e,t⟩ := emptyGap ha h pre
    have small : width q ≤ K := lim (h,q) (by simp)
    refine ⟨by rw [transmit,e,partBody ha here,walkSize tail,f],?_⟩
    have eq : extra A U - pairs A T ((h,q)::gs) = (extra A U - extra A V) +
        (extra A V - (left A q * body A W + blank (sizeL q) * extra A W)) +
        blank (sizeL q) * (extra A W - pairs A T gs) := by
      rw [pairs,f]
      ring
    rw [eq]
    exact plusDeg (plusDeg (t.trans (by omega)) ((groupBound ha here).trans (by omega)))
      (blankMul _ d)
end
end BonsaiGaps

open Polynomial Finset BonsaiLeaf BonsaiLong BonsaiFull BonsaiGaps in
theorem bonsai_spine_group_expansion {n K : ℕ} {A : Fin n → Fin n → Prop}
    {U T : Finset (Fin n)} (ha : is_bonsai_ancestor_order A) (ht : T.card ≤ K)
    (gs : List (Chunk n)) (lim : ∀ g ∈ gs, width g.2 ≤ K)
    (w : Walk A U T (expand gs)) :
    body A U = transmit A T gs ∧
    (data A U - (X * transmit A T gs + pairs A T gs)).natDegree ≤ K+2 := by
  obtain ⟨e,d⟩ := evalGroups ha ht gs lim w
  refine ⟨e,?_⟩
  rw [← e, ← sub_sub]
  exact d
