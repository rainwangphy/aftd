import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiSingleStretchWindow
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiSpineFullFactorization
import AFTD.Kb.Tcs.BonsaiSpineHighSpan
import AFTD.Kb.Tcs.BonsaiLeafPolynomialWindow
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiHookRow

/-!
# bonsai_spine_scattered_window

Topic: combinatorics   Node: 302f69a7f307

Provenance: original. Related work: OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2536. High-order hook recovery for a path with boundedly many off-path vertices even when the internal attachment points are far apart. Companion expansion tested in experiment 81513.

Take two rooted ancestor orders on Fin n, each with the following cut at budget K. Follow a path recording off-path side forests in order, first an upper list whose last side is nonempty if there is a list, then a middle list, then K+2 vertices without sides, leaving a terminal forest whose body is not divisible by the outer variable. The part after the upper list begins with K+2 vertices without sides. The middle list length plus K+2 is at least n−K. Assume 2(K+1)·2^(4(K+1))·(K+2)^(2(K+1)(K+2)) < n−(K+1). If hook moments agree at orders n−i for 0≤i≤K+1, then the middle lists have the same length, the upper lists have pairwise isomorphic side forests in the same order, the unions of the middle side forests are isomorphic and the terminal forests are isomorphic.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace BonsaiFull
open Polynomial Finset BonsaiLeaf BonsaiLong
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {n K : ℕ} {A B : Fin n → Fin n → Prop} {U V W T : Finset (Fin n)}
    {l m q : List (Finset (Fin n))}

lemma chain (a : Walk A U V l) (b : Walk A V W m) : Walk A U W (l++m) := by
  induction a with
  | nil => exact b
  | cons hx rt un d p _ ih =>
    rw [List.cons_append]
    exact .cons hx rt un d p (ih b)

lemma leafCap (ha : is_bonsai_ancestor_order A) (w : Walk A U W l) :
    (tips A U).card + l.length ≤ U.card + 1 := by
  induction w with
  | nil W =>
    have h : tips A W ⊆ W := filter_subset _ _
    exact (Nat.add_zero _).le.trans ((card_le_card h).trans (Nat.le_succ _))
  | @cons U V W G x l hx rt un a d t ih =>
    have sz := card_erase_add_one hx
    rw [un,card_union_of_disjoint d] at sz
    rw [List.length_cons]
    rcases (U.erase x).eq_empty_or_nonempty with z|p
    · have := walkSize t
      have h := congrArg Finset.card z
      rw [un,card_union_of_disjoint d,card_empty] at h
      have y : (tips A U).card ≤ U.card := card_le_card (filter_subset _ _)
      unfold width at *
      omega
    rw [tipStep ha hx rt p,un]
    have s : tips A (V∪G) ⊆ tips A V ∪ G := by
      intro v hv
      obtain ⟨f,g⟩ := mem_filter.mp hv
      rcases mem_union.mp f with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨h, fun u hu => g u (mem_union_left _ hu)⟩)
      exact mem_union_right _ h
    have := (card_le_card s).trans (card_union_le _ _)
    omega

structure Cut (A : Fin n → Fin n → Prop) (K : ℕ)
    (l q : List (Finset (Fin n))) (T : Finset (Fin n)) : Prop where
  trace : ∃ U V W, Walk A univ U l ∧ Walk A U V (List.replicate (K+2) ∅) ∧
    Walk A U W q ∧ Walk A W T (List.replicate (K+2) ∅)
  length : n-K ≤ q.length+(K+2)
  upper : ready l.reverse
  bottom : ¬(X:Plane) ∣ body A T

def mainPart (A : Fin n → Fin n → Prop) (K : ℕ)
    (l q : List (Finset (Fin n))) (T : Finset (Fin n)) :=
  top A l.reverse * (X^(q.length+(K+2)+1) * form A (sides q) * body A T)

lemma cutData (ha : is_bonsai_ancestor_order A) (c : Cut A K l q T) (hk : K+2 ≤ n) :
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

def same (A B : Fin n → Fin n → Prop) (I J : Finset (Fin n)) : Prop :=
  ∃ f : Fin n → Fin n, Set.BijOn f (↑I) (↑J) ∧
      ∀ x ∈ I, ∀ y ∈ I, A x y ↔ B (f x) (f y)

lemma sameForm (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (e : form A U = form B V) : same A B U V := by
  have c := congrArg Polynomial.natDegree e
  rw [(fd ha _).2,(fd hb _).2] at c
  exact forestIso ha hb c e

lemma sameList (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (e : l.map (form A) = m.map (form B)) : List.Forall₂ (same A B) l m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => exact .nil
    | cons => simp at e
  | cons x l ih =>
    cases m with
    | nil => simp at e
    | cons y m =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at e
      exact .cons (sameForm ha hb e.1) (ih e.2)

end
end BonsaiFull

set_option maxHeartbeats 1000000 in
open Polynomial Finset BonsaiLeaf BonsaiLong BonsaiFull in
theorem bonsai_spine_scattered_window {n K : ℕ} {A B : Fin n → Fin n → Prop}
    {l q m s : List (Finset (Fin n))} {T V : Finset (Fin n)}
    (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (large : 2*(K+1)*2^(4*(K+1))*(K+2)^(2*(K+1)*(K+2)) < n-(K+1))
    (a : Cut A K l q T) (b : Cut B K m s V)
    (he : ∀ i ≤ K+1, bonsai_hook_moment A (n-i) = bonsai_hook_moment B (n-i)) :
    q.length = s.length ∧ List.Forall₂ (same A B) l.reverse m.reverse ∧
      same A B (sides q) (sides s) ∧ same A B T V := by
  have hk : K+2 ≤ n := by omega
  obtain ⟨la,ea,va⟩ := cutData ha a hk
  obtain ⟨lb,eb,vb⟩ := cutData hb b hk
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
  obtain ⟨len,h,g,k⟩ := bonsai_spine_full_factorization ha hb a.upper b.upper a.bottom b.bottom f
  exact ⟨by omega, sameList ha hb (readTop ha hb h),sameForm ha hb g,sameForm ha hb (readBody k).2⟩
