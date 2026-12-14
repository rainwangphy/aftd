import AFTD.Prelude
import AFTD.Kb.Tcs.LuShiftLayerPrefixIff
import AFTD.Kb.Tcs.LuShiftDegreeGap
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuShiftNextDropIff
import AFTD.Kb.Tcs.LuEdgeCycleStateBounds
import AFTD.Kb.Tcs.LuPooledSurvivorCount
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.CslibURMStateExt
import AFTD.Kb.Tcs.G

/-!
# lu_pooled_prefix_balance

Topic: graphs   Node: ce8cbd3d3879

Provenance: helper lemma. For OP-3475, arXiv:2612.15984, Conjecture 1. AFTD complementary factor shift, conditional losses and runs.

Over a finite field with 2 nonzero and j+1<n, count all nonzero determinant states passing the first j+1 splits at their own degree, also requiring that degree at least j+1. The top part counts exactly the survivors through j+1, and the top and lower parts together count the survivors through j.
-/

namespace LUGap
open Polynomial LUCurve LUShift Finset LUEdge Classical
variable {F : Type} [Field F] {n r : ℕ} {K : F} {B P : F[X]}

/-- The first r splits of the no-short-relation test, at the actual degree. -/
def splitTest (B P : F[X]) (r : ℕ) : Prop :=
  r ≤ B.natDegree ∧
  ∀ a b : ℕ, a+b=B.natDegree → b ≤ r → ∀ f g : F[X],
      Low f a → Low g b → B ∣ f-P*g → f=0 ∧ g=0

lemma test_run (hk : K ≠ 0) (h : State n K B P) (hr : r < n) :
    splitTest B P r ↔ ∀ i < r, ((shift n K)^[i+1] (B,P)).1.natDegree=n-1 := by
  by_cases le : r ≤ B.natDegree
  · rw [splitTest,and_iff_right le,lu_shift_layer_prefix_iff hk h le]
  refine iff_of_false (fun e => le e.1) fun run => ?_
  have top : ∀ i ≤ r-1, ((shift n K)^[i] (shift n K (B,P))).1.natDegree=n-1 := by
    intro i hi
    rw [←Function.iterate_succ_apply]
    exact run i (by omega)
  have bg : (shift n K (B,P)).1.natDegree=n-1 := run 0 (by omega)
  have alt := lu_shift_degree_gap hk (h.shifted hk) (show r-1 ≤ n-2 by omega) top
  dsimp only at alt
  change (_ ∧ ((X^n-(X^n-P)%LUShift.factor n K B P)%LUShift.factor n K B P).natDegree = r-1) ∨
    n+(r-1) ≤ _ + ((X^n-(X^n-P)%LUShift.factor n K B P)%LUShift.factor n K B P).natDegree at alt
  rw [restore (h.other hk)] at alt
  have de := complement_degree h hk
  have sm := (iter (h.shifted hk) hk (r-1+1)).small
  omega

/-- Count all initial triples passing the polynomial test, optionally restricting to the top. -/
noncomputable def prefixPool (F : Type) [Field F] (n r : ℕ) (top : Bool) : ℕ :=
  Nat.card { t : F × F[X] × F[X] //
    t.1 ≠ 0 ∧ State n t.1 t.2.1 t.2.2 ∧ splitTest t.2.1 t.2.2 r ∧
    (t.2.1.natDegree=n-1 ↔ top=true) }
end LUGap

open Polynomial Finset LUEdge LUShift LUGap in
theorem lu_pooled_prefix_balance {F : Type} [Field F] [Finite F] (h2 : (2:F) ≠ 0)
    {n j : ℕ} (hj : j+1 < n) :
    prefixPool F n (j+1) true = lu_pooled_survivor_count F n (j+1) ∧
    prefixPool F n (j+1) true + prefixPool F n (j+1) false =
      lu_pooled_survivor_count F n j := by
  classical
  let := Fintype.ofFinite F
  let S := (univ.erase (0:F)).biUnion (fun K => ({K} : Finset F) ×ˢ states n K)
  let f := fun t : F × F[X] × F[X] => (t.1, shift n t.1 t.2)
  let good := fun t : F × F[X] × F[X] => t.2.1.natDegree=n-1
  have mem (t : F × F[X] × F[X]) : t ∈ S ↔ t.1 ≠ 0 ∧ State n t.1 t.2.1 t.2.2 := by
    rcases t with ⟨k,D,Y⟩
    simp only [S,mem_biUnion,mem_product,mem_erase,mem_univ,and_true,mem_singleton,mem_states h2]
    simp
  have hi : Set.InjOn f ↑S := by
    rintro ⟨K,B,P⟩ hx ⟨L,D,Q⟩ hy he
    obtain ⟨e,t⟩ := Prod.mk.inj he
    change K=L at e
    subst L
    obtain ⟨hk,h⟩ := (mem _).mp hx
    exact Prod.ext rfl (h.inject ((mem _).mp hy).2 hk t)
  have hm : Set.MapsTo f ↑S ↑S := by
    intro t ht
    obtain ⟨hk,h⟩ := (mem _).mp ht
    exact (mem _).mpr ⟨hk,h.shifted hk⟩
  have im : S.image f=S := eq_of_subset_of_card_le
    (by rintro x hx;obtain ⟨y,hy,rfl⟩ := mem_image.mp hx;exact hm hy) (card_image_of_injOn hi).ge
  let R := S.filter fun t => splitTest t.2.1 t.2.2 (j+1)
  let T := S.filter fun t => ∀ i ≤ j, ((shift n t.1)^[i] t.2).1.natDegree=n-1
  have eq : R.image f = T := by
    ext t
    simp only [mem_image,R,T,mem_filter]
    constructor
    · rintro ⟨s,⟨hs,a⟩,rfl⟩
      obtain ⟨hk,h⟩ := (mem _).mp hs
      refine ⟨hm hs,fun i he => ?_⟩
      have e := (test_run hk h hj).mp a i (by omega)
      rwa [Function.iterate_succ_apply] at e
    · rintro ⟨ht,b⟩
      obtain ⟨s,hs,rfl⟩ := mem_image.mp (show t ∈ S.image f by rwa [im])
      obtain ⟨hk,h⟩ := (mem _).mp hs
      refine ⟨s,⟨hs,(test_run hk h hj).mpr (fun i he => ?_)⟩,rfl⟩
      rw [Function.iterate_succ_apply]
      exact b i (by omega)
  have hsize (U : Finset (F × F[X] × F[X])) : Nat.card U=U.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  have ct : lu_pooled_survivor_count F n j = T.card := by
    rw [←hsize,lu_pooled_survivor_count]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro t
    change _ ↔ t ∈ T
    unfold T
    rw [mem_filter,mem]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2 0 (by omega),h.2⟩⟩
  constructor
  · rw [prefixPool,lu_pooled_survivor_count]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro t
    refine and_congr_right fun hk => and_congr_right fun h => ?_
    simp only [test_run hk h hj,eq_self,iff_true]
    constructor
    · rintro ⟨r,hg⟩
      refine ⟨hg,?_⟩
      rintro (_|i) hi
      · exact hg
      exact r i (by omega)
    · rintro ⟨hg,r⟩
      exact ⟨fun i hi => r _ (by omega),hg⟩
  have sizes (b : Bool) : prefixPool F n (j+1) b =
      (R.filter (fun t => good t ↔ b=true)).card := by
    rw [←hsize,prefixPool]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro t
    change _ ↔ t ∈ R.filter _
    simp only [R,mem_filter,mem,good,and_assoc]
  have c : (R.image f).card=R.card := card_image_of_injOn (hi.mono (filter_subset _ _))
  rw [sizes,sizes,ct,←eq,c]
  simpa using card_filter_add_card_filter_not (s:=R) good
