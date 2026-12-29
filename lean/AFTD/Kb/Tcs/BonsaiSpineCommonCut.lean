import AFTD.Prelude
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiSpineHighSpan
import AFTD.Kb.Tcs.BonsaiSingleStretchWindow
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.BonsaiSpineScatteredWindow
import AFTD.Kb.Tcs.BonsaiSpineFullFactorization
import AFTD.Kb.Tcs.BonsaiLeafPolynomialWindow
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiHookRow

/-!
# bonsai_spine_common_cut

Topic: combinatorics   Node: 9e37772fd132

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-3381. Step toward bonsai_spine_defect_recognition in the bounded path defect argument.

A walk removes a root of the current forest at each step and puts aside a side forest disjoint from and incomparable with the continuation. Its length is the number of steps. For rooted ancestor orders A,B on Fin n, use walks from the whole tree with upper lists l,m and middle lists q,s respectively. From the end of each upper list a walk of K+2 steps with empty sides is possible and the last upper side is nonempty if the upper list is nonempty. Each middle list has length at least n−K minus K+2 and is followed by K+2 steps with empty sides ending at T,V respectively. Assume the total lengths before those final steps are equal, 2(K+1)·2^(4(K+1))·(K+2)^(2(K+1)(K+2)) < n−(K+1), and the hook moments agree at n−i for 0≤i≤K+1. Then the two upper lengths agree and the middle lengths agree. The top polynomials of the reversed upper lists agree, as do the ordered lists of upper forest forms, the forms of the unions of middle sides and the products of the middle forms. Both the body polynomials and the forms of T and V agree. The upper sides are pairwise isomorphic in order, the unions of middle sides are isomorphic, and T and V are isomorphic.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BonsaiFull
open Polynomial Finset BonsaiLeaf BonsaiLong
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {n K : ℕ} {A B : Fin n → Fin n → Prop} {U W T V : Finset (Fin n)}
    {l q m s : List (Finset (Fin n))}

/-- A path with a long empty stretch on either side of its middle.
The terminal forest at the chosen depth is unrestricted. -/
structure CommonCut (A : Fin n → Fin n → Prop) (K : ℕ)
    (l q : List (Finset (Fin n))) (T : Finset (Fin n)) : Prop where
  trace : ∃ U V W, Walk A univ U l ∧ Walk A U V (List.replicate (K+2) ∅) ∧
    Walk A U W q ∧ Walk A W T (List.replicate (K+2) ∅)
  length : n-K ≤ q.length+(K+2)
  upper : ready l.reverse

lemma CommonCut.bounds (c : CommonCut A K l q T)
    (ha : is_bonsai_ancestor_order A) (hk : K+2 ≤ n) :
    {x | ∀ y, A x y → x=y}.ncard ≤ K+1 ∧
    (data A univ - mainPart A K l q T).natDegree ≤ n-K ∧
    X^(n-K+1) ∣ mainPart A K l q T := by
  obtain ⟨U,V,W,p,a,b,t⟩ := c.trace
  have low := bonsai_spine_high_span ha p a b t
  have large := c.length
  refine ⟨?_,low.trans (by omega),?_⟩
  · have h := leafCap ha (chain p (chain b t))
    rw [List.length_append,List.length_append,List.length_replicate,
      card_univ,Fintype.card_fin] at h
    have eq : {x | ∀ y, A x y → x=y}.ncard = (tips A univ).card := by
      rw [←Set.ncard_coe_finset]
      congr 1
      ext
      simp [tips]
    rw [eq]
    omega
  · unfold mainPart
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (pow_dvd_pow _ (by omega)) _) _) _

lemma walkFormProd (w : Walk A U W q) :
    form A (sides q) = (q.map (form A)).prod := by
  induction w with
  | nil => simp [sides, BonsaiLeaf.empty]
  | @cons U V W G x l hx rt un a d t ih =>
    have ap : apart A (sides l) G :=
      fun y hy z hz => a y (sides_sub t hy) z hz
    have dj : Disjoint (sides l) G := d.mono_left (sides_sub t)
    have f : form A (sides (G::l)) = form A (sides l) * form A G :=
      mul_form ap dj
    rw [f,ih,List.map_cons,List.prod_cons,mul_comm]

/-- Read the upper code before cancelling the common power of the path
variable. The depth equality determines that power even for a terminal
body which itself contains a factor of the path variable. -/
lemma commonCutFactors (ha : is_bonsai_ancestor_order A)
    (hb : is_bonsai_ancestor_order B) (hl : ready l.reverse) (hm : ready m.reverse)
    (depth : l.length + q.length = m.length + s.length)
    (eq : mainPart A K l q T = mainPart B K m s V) :
    l.length = m.length ∧ q.length = s.length ∧
    top A l.reverse = top B m.reverse ∧ l.map (form A) = m.map (form B) ∧
    form A (sides q) = form B (sides s) ∧ body A T = body B V := by
  let u := q.length+(K+2)+1
  let v := s.length+(K+2)+1
  obtain ⟨e,et⟩ := splitMonic
    (((monic_X_pow u).mul (fd ha (sides q)).1).mul (bm ha T))
    (((monic_X_pow v).mul (fd hb (sides s)).1).mul (bm hb V))
    (relSpan ha u (sides q) T B hm) (relSpan hb v (sides s) V A hl) eq
  have ord : l.map (form A) = m.map (form B) := by
    simpa only [List.map_reverse,List.reverse_reverse] using
      congrArg List.reverse (readTop ha hb et)
  have hlen : l.length = m.length := by
    simpa only [List.length_map] using congrArg List.length ord
  have qlen : q.length = s.length := by omega
  have uv : u = v := by unfold u v; rw [qlen]
  rw [uv,mul_assoc,mul_assoc] at e
  have nz : (X : Plane)^v ≠ 0 := (monic_X_pow v).ne_zero
  obtain ⟨eb,ef⟩ := splitMonic (bm ha T) (bm hb V)
    (relBody hb A (sides s) T).symm (relBody ha B (sides q) V).symm
    (mul_left_cancel₀ nz e)
  exact ⟨hlen,qlen,et,ord,ef,eb⟩

end
end BonsaiFull

set_option maxHeartbeats 1000000 in
open Polynomial Finset BonsaiLeaf BonsaiLong BonsaiFull in
theorem bonsai_spine_common_cut {n K : ℕ} {A B : Fin n → Fin n → Prop}
    {l q m s : List (Finset (Fin n))} {T V : Finset (Fin n)}
    (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (large : 2*(K+1)*2^(4*(K+1))*(K+2)^(2*(K+1)*(K+2)) < n-(K+1))
    (a : CommonCut A K l q T) (b : CommonCut B K m s V)
    (depth : l.length + q.length = m.length + s.length)
    (he : ∀ i ≤ K+1, bonsai_hook_moment A (n-i) = bonsai_hook_moment B (n-i)) :
    l.length = m.length ∧ q.length = s.length ∧
    top A l.reverse = top B m.reverse ∧ l.map (form A) = m.map (form B) ∧
    form A (sides q) = form B (sides s) ∧ (q.map (form A)).prod = (s.map (form B)).prod ∧
    body A T = body B V ∧ form A T = form B V ∧
    List.Forall₂ (same A B) l m ∧ same A B (sides q) (sides s) ∧ same A B T V := by
  have hk : K+2 ≤ n := by omega
  obtain ⟨la,ea,va⟩ := a.bounds ha hk
  obtain ⟨lb,eb,vb⟩ := b.bounds hb hk
  have eq := bonsai_leaf_polynomial_window ha hb la lb large he
  have f : mainPart A K l q T = mainPart B K m s V := by
    by_contra ne
    have low := natDegree_le_of_dvd (dvd_sub va vb) (sub_ne_zero.mpr ne)
    rw [natDegree_X_pow] at low
    have h := diffDeg A B (K:=K) (r:=n-K) (by omega) (by omega) eq
    have w := subDeg h (subDeg ea eb)
    rw [show data A univ - data B univ -
        (data A univ - mainPart A K l q T - (data B univ - mainPart B K m s V)) =
        mainPart A K l q T - mainPart B K m s V by ring] at w
    omega
  obtain ⟨hlen,qlen,et,ord,ef,ebody⟩ := commonCutFactors ha hb a.upper b.upper depth f
  obtain ⟨_,_,_,_,_,qa,_⟩ := a.trace
  obtain ⟨_,_,_,_,_,sb,_⟩ := b.trace
  have ep := (walkFormProd qa).symm.trans (ef.trans (walkFormProd sb))
  have terminal := (readBody ebody).2
  exact ⟨hlen,qlen,et,ord,ef,ep,ebody,terminal,sameList ha hb ord,
    sameForm ha hb ef,sameForm ha hb terminal⟩
