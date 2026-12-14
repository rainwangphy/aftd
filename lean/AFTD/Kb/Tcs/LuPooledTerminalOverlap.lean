import AFTD.Prelude
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuShiftFree
import AFTD.Kb.Tcs.LuShiftNextDropIff
import AFTD.Kb.Tcs.LuShiftDegreeGap
import AFTD.Kb.Tcs.LuPooledSurvivorCount
import AFTD.Kb.Tcs.LuEdgeCycleStateBounds
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.CslibURMStateExt
import AFTD.Kb.Tcs.SymB

/-!
# lu_pooled_terminal_overlap

Topic: graphs   Node: d0222cf0d832

Provenance: helper lemma. For OP-3475, arXiv:2612.15984, Conjecture 1. AFTD complementary factor shift, conditional losses and runs.

Let F be a finite field in Type with 2 nonzero. For n at least five, write S(j) for lu_pooled_survivor_count F n j. Then S(n−5)+S(n−3)=2S(n−4).
-/

open Polynomial LUShift in
theorem lu_shift_penultimate_predecessor {F : Type} [Field F] (h2 : (2:F) ≠ 0)
    {n : ℕ} {K : F} {B P : F[X]} (hn : 5 ≤ n) (hk : K ≠ 0)
    (h : State n K B P)
    (run : ∀ i ≤ n-5, ((shift n K)^[i] (B,P)).1.natDegree=n-1)
    (bad : ((shift n K)^[n-4] (B,P)).1.natDegree ≠ n-1) :
    ((X^n-P)%B).natDegree = n-2 := by
  have hb : B.natDegree=n-1 := run 0 (Nat.zero_le _)
  have next : ((shift n K)^[n-4] (B,P)).1.natDegree=n-3 := by
    have hle := LUGap.gap h2 (LUGap.iter h hk (n-4)) (by omega) bad
    have hq := (LUGap.iter h hk (n-4)).symB
    set D := ((shift n K)^[n-4] (B,P)).1
    have ne : D.natDegree ≠ n-4 := by
      intro e
      have he := congrArg (fun f : F[X] => f.coeff (n-4)) hq
      have eq : (-1:F[X])^(n+1) = C ((-1:F)^(n+1)) := by simp
      have hm : D.Monic := (LUGap.iter h hk (n-4)).monic
      rw [LUCurve.neg_coeff,eq,coeff_C_mul,show D.coeff (n-4)=1 by rw [← e];exact hm,
        show n+1=n-4+5 by omega,pow_add,show (-1:F)^5= -1 by ring] at he
      exact mul_ne_zero h2 (pow_ne_zero (n-4) (neg_ne_zero.mpr one_ne_zero))
        (by linear_combination he)
    obtain ⟨_,_,_,_,_,dd,_⟩ := LUGap.pull h hk (show n-5 ≤ n-2 by omega) run
    rw [show n-5+1=n-4 by omega] at dd
    change _ = D.natDegree at dd
    omega
  have alt := lu_shift_degree_gap hk h (show n-5 ≤ n-2 by omega) run
  dsimp only at alt
  rw [show n-5+1=n-4 by omega,next] at alt
  have := (h.flip.sizes hk).2.2
  omega

namespace LUGap
open Polynomial Finset Classical LUShift LUEdge
variable {F : Type} [Field F] {n : ℕ} {K : F} {B P : F[X]}

lemma neighbor (h2 : (2:F) ≠ 0) (hn : 5 ≤ n) (hk : K ≠ 0)
    (h : State n K B P)
    (mid : ∀ i ≤ n-5, ((shift n K)^[i] (shift n K (B,P))).1.natDegree=n-1) :
    B.natDegree=n-1 ∨ ((shift n K)^[n-4] (shift n K (B,P))).1.natDegree=n-1 := by
  refine or_iff_not_imp_right.mpr fun bad => ?_
  have e := lu_shift_penultimate_predecessor h2 hn hk (h.shifted hk) mid bad
  change ((X^n-(X^n-P)%factor n K B P)%factor n K B P).natDegree=n-2 at e
  rw [restore (h.other hk)] at e
  have hb : (shift n K (B,P)).1.natDegree=n-1 := mid 0 (by omega)
  have hh := complement_degree h hk
  omega

lemma overlap {α : Type} (S : Finset α) (f : α → α) (good : α → Prop) (j : ℕ)
    (hi : Set.InjOn f ↑S) (hm : Set.MapsTo f ↑S ↑S)
    (hne : ∀ x ∈ S, (∀ i ≤ j, good (f^[i] (f x))) →
      good x ∨ good (f^[j+1] (f x))) :
    let T := fun d : ℕ => S.filter (fun x => ∀ i ≤ d, good (f^[i] x))
    (T j).card+(T (j+2)).card = 2*(T (j+1)).card := by
  let T := fun d : ℕ => S.filter (fun x => ∀ i ≤ d, good (f^[i] x))
  have im : S.image f=S := eq_of_subset_of_card_le
    (by rintro x hx;obtain ⟨y,hy,rfl⟩ := mem_image.mp hx; exact hm hy) (card_image_of_injOn hi).ge
  have union : T (j+1) ∪ (T (j+1)).image f = T j := by
    ext x
    simp only [T,mem_union,mem_image,mem_filter]
    constructor
    · rintro (⟨h,r⟩|⟨y,⟨h,r⟩,rfl⟩)
      · exact ⟨h,fun i e => r i (by omega)⟩
      · exact ⟨hm h,fun i e => by rw [←Function.iterate_succ_apply];exact r _ (by omega)⟩
    · rintro ⟨hx,r⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (show x ∈ S.image f by rwa [im])
      rcases hne y hy r with a|a
      · refine Or.inr ⟨y,⟨hy,?_⟩,rfl⟩
        rintro (_|i) h
        · exact a
        rw [Function.iterate_succ_apply]
        exact r i (by omega)
      · refine Or.inl ⟨hx,fun i e => ?_⟩
        rcases e.eq_or_lt with e|e
        · rwa [e]
        exact r i (by omega)
  have inter : T (j+1) ∩ (T (j+1)).image f = (T (j+2)).image f := by
    ext x
    simp only [T,mem_inter,mem_image,mem_filter]
    constructor
    · rintro ⟨⟨_,r⟩,y,⟨h,a⟩,rfl⟩
      refine ⟨y,⟨h,?_⟩,rfl⟩
      rintro (_|i) e
      · exact a 0 (by omega)
      rw [Function.iterate_succ_apply]
      exact r i (by omega)
    · rintro ⟨y,⟨h,r⟩,rfl⟩
      exact ⟨⟨hm h,fun i e => by rw [←Function.iterate_succ_apply];exact r _ (by omega)⟩,
        y,⟨h,fun i e => r i (by omega)⟩,rfl⟩
  have ci (k : ℕ) : ((T k).image f).card=(T k).card :=
    card_image_of_injOn (hi.mono (filter_subset _ _))
  have eq := card_union_add_card_inter (T (j+1)) ((T (j+1)).image f)
  rw [union,inter,ci,ci,←two_mul] at eq
  exact eq
end LUGap

open Polynomial Finset LUShift LUEdge in
theorem lu_pooled_terminal_overlap {F : Type} [Field F] [Finite F] (h2 : (2:F) ≠ 0)
    (n : ℕ) (hn : 5 ≤ n) :
    lu_pooled_survivor_count F n (n-5) + lu_pooled_survivor_count F n (n-3) =
      2 * lu_pooled_survivor_count F n (n-4) := by
  classical
  let := Fintype.ofFinite F
  let S := (univ.erase (0:F)).biUnion (fun K => ({K} : Finset F) ×ˢ states n K)
  let f := fun t : F × F[X] × F[X] => (t.1, shift n t.1 t.2)
  let test := fun t : F × F[X] × F[X] => t.2.1.natDegree = n-1
  have mem (t : F × F[X] × F[X]) : t ∈ S ↔ t.1 ≠ 0 ∧ State n t.1 t.2.1 t.2.2 := by
    rcases t with ⟨k,D,Y⟩
    simp only [S,mem_biUnion,mem_product,mem_erase,mem_univ,and_true,mem_singleton,mem_states h2]
    simp
  have eq (t : F × F[X] × F[X]) (i : ℕ) :
      (f^[i] t) = (t.1,(shift n t.1)^[i] t.2) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
  let cut := fun (G : F × F[X] × F[X] → Prop) (j : ℕ) => S.filter (fun t => ∀ i ≤ j, G (f^[i] t))
  have hsize (j : ℕ) : lu_pooled_survivor_count F n j =
      (cut test j).card := by
    let T := cut test j
    have ht : Nat.card T = T.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    change _= T.card
    rw [←ht,lu_pooled_survivor_count]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro t
    change _ ↔ t ∈ cut test j
    have test_mem (G : F × F[X] × F[X] → Prop) : t ∈ cut G j ↔ t ∈ S ∧ ∀ i ≤ j, G (f^[i] t) := mem_filter
    rw [test_mem,mem]
    simp only [test,eq]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2 0 (by omega),h.2⟩⟩
  rw [hsize,hsize,hsize,show n-3=n-5+2 by omega,show n-4=n-5+1 by omega]
  refine LUGap.overlap S f test (n-5) ?_ ?_ ?_
  · rintro ⟨K,B,P⟩ hx ⟨L,D,Q⟩ hy he
    obtain ⟨e,t⟩ := Prod.mk.inj he
    change K=L at e
    subst L
    obtain ⟨hk,h⟩ := (mem _).mp hx
    exact Prod.ext rfl (h.inject ((mem _).mp hy).2 hk t)
  · intro t ht
    obtain ⟨hk,h⟩ := (mem _).mp ht
    exact (mem _).mpr ⟨hk,h.shifted hk⟩
  · rintro ⟨K,B,P⟩ ht r
    obtain ⟨hk,h⟩ := (mem _).mp ht
    simp only [test,eq] at r ⊢
    rw [show n-5+1=n-4 by omega]
    exact LUGap.neighbor h2 hn hk h r
