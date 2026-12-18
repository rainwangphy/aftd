import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiBackgroundCopies
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiForestTransform
import AFTD.Kb.Tcs.BonsaiForestTransformGenericParameter
import AFTD.Kb.Tcs.BonsaiCommonInnerOfImproper
import AFTD.Kb.Tcs.BonsaiParametricIntegralSeparation
import AFTD.Kb.Tcs.BonsaiPolynomialErrorVanishes
import AFTD.Kb.Tcs.BonsaiBackgroundHighPolynomial
import AFTD.Kb.Tcs.BonsaiForestTransformData
import AFTD.Kb.Tcs.BonsaiForestTransformInjective
import AFTD.Kb.Tcs.BonsaiForestFamilyEval
import AFTD.Kb.Tcs.BonsaiForestFamily
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_background_forest_rigidity

Topic: combinatorics   Node: 4f9536565bb7

Provenance: original. Related work: OP-3598. A partial result on arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. Extends bonsai_repeated_forest_rigidity to differing fixed backgrounds and data above any fixed cutoff. Experiments 66511 and 66568.

For any natural n and two inclusive rooted ancestor orders A and B on Fin n, let U,V,Y,Z be subsets of Fin n with U nonempty, |U|=|Y|, and |V|=|Z|. Fix any natural M and any infinite set T of natural numbers. Suppose for every k in T there exist N and two relations R,S on Fin N such that bonsai_background_copies A U V k R and bonsai_background_copies B Y Z k S hold and their mth bonsai_hook_moment values agree for every natural m with M<m≤N. Then there exists a function from Fin n to Fin n mapping U bijectively onto Y and preserving and reflecting ancestry there, and another function mapping V bijectively onto Z and preserving and reflecting ancestry there.
-/

open Polynomial
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
namespace BonsaiRig
open Polynomial
noncomputable section
variable {n : ℕ} {A B : Fin n → Fin n → Prop} {U V Y Z : Finset (Fin n)}

def edge (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :=
  ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ A x y

lemma star (hA : is_bonsai_ancestor_order A) (e : ¬ edge A U) (z : ℝ) :
    bonsai_forest_transform A U z = (1 + C z * X)^U.card := by
  classical
  have p := Finset.prod_one_add (f := fun _ : Fin n => C z * X) U
  rw [Finset.prod_const] at p
  rw [p,bonsai_forest_transform]
  refine Finset.sum_congr rfl fun S hs => ?_
  have c : U.filter (fun x => ∃ y ∈ S, A x y) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,y,b,r⟩ := Finset.mem_filter.mp hx
      have h : x = y := by
        by_contra ne
        exact e ⟨x,a,y,Finset.mem_powerset.mp hs b,ne,r⟩
      exact h.symm ▸ b
    exact fun hx => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hs hx,x,hx,hA.1 x⟩
  rw [c,Finset.prod_const,mul_pow,map_pow]

def integral (A : Fin n → Fin n → Prop) (U V : Finset (Fin n)) (z : ℝ) (k : ℕ) :=
  ∫ x in (0:ℝ)..1, (bonsai_forest_transform A V z).eval x *
      ((bonsai_forest_transform A U z).eval x)^k

def affine (A B : Fin n → Fin n → Prop) (U V Y Z : Finset (Fin n)) :=
  ∀ z : ℝ, 0 < z → ∃ u v : ℝ, ∀ k : ℕ, integral A U V z k - integral B Y Z z k = u + k*v

lemma read (T : Set ℝ) (hi : T.Infinite)
    (h : ∀ z ∈ T, bonsai_forest_transform A U z = bonsai_forest_transform B Y z) :
    ∀ z : ℝ, bonsai_forest_transform A U z = bonsai_forest_transform B Y z := by
  have eq : bonsai_forest_family A U = bonsai_forest_family B Y := by
    apply Polynomial.ext
    intro m
    apply eq_of_infinite_eval_eq
    refine hi.mono ?_
    intro z hz
    have t := congrArg (fun p : Polynomial ℝ => p.coeff m) (h _ hz)
    rw [←bonsai_forest_family_eval,←bonsai_forest_family_eval] at t
    simpa only [Set.mem_setOf_eq,coeff_map,coe_evalRingHom] using t
  intro z
  rw [←bonsai_forest_family_eval,←bonsai_forest_family_eval,eq]

lemma directed (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (hu : U.Nonempty) (d : U.card = Y.card) (a : affine A B U V Y Z)
    (e : edge A U ∨ edge A V) :
    (∀ z : ℝ, bonsai_forest_transform A U z = bonsai_forest_transform B Y z) ∧
    (∀ z : ℝ, bonsai_forest_transform A V z = bonsai_forest_transform B Z z) := by
  have hy := Finset.card_pos.mp (d ▸ Finset.card_pos.mpr hu : 0 < Y.card)
  obtain ⟨bad,fin,good⟩ := bonsai_forest_transform_generic_parameter hA U V hu e
  have hi := (Set.Ioi_infinite (0:ℝ)).sdiff fin
  have matchZ (z : ℝ) (hz : 0 < z) (nz : z ∉ bad) :
      bonsai_forest_transform A U z = bonsai_forest_transform B Y z ∧
      bonsai_forest_transform A V z = bonsai_forest_transform B Z z := by
    obtain ⟨dp,p0,p1,_,pm⟩ := bonsai_forest_transform_data hA U hz
    obtain ⟨dq,q0,q1,_,qm⟩ := bonsai_forest_transform_data hB Y hz
    obtain ⟨_,_,_,c,_⟩ := bonsai_forest_transform_data hA V hz
    obtain ⟨_,_,_,g,_⟩ := bonsai_forest_transform_data hB Z hz
    obtain ⟨u,v,t⟩ := a z hz
    refine bonsai_parametric_integral_separation _ _ _ _ (dp.trans (d.trans dq.symm)) ?_
      (pm hu) (qm hy) p0 q0 (by rw [p1,q1,d]) c g u v t
    intro R dr _
    by_contra imp
    have pos : 0 < (bonsai_forest_transform A U z).natDegree := by rw [dp]; exact Finset.card_pos.mpr hu
    obtain ⟨H,F,G,dh,p,q⟩ := bonsai_common_inner_of_improper _ _ pos imp
    exact dh.not_ge (good z hz nz R H F G dr p q)
  exact ⟨read _ hi (fun z hz => (matchZ z hz.1 hz.2).1),
    read _ hi (fun z hz => (matchZ z hz.1 hz.2).2)⟩

lemma separate (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (hu : U.Nonempty) (d : U.card = Y.card) (b : V.card = Z.card) (a : affine A B U V Y Z) :
    (∀ z : ℝ, bonsai_forest_transform A U z = bonsai_forest_transform B Y z) ∧
    (∀ z : ℝ, bonsai_forest_transform A V z = bonsai_forest_transform B Z z) := by
  by_cases e : edge A U ∨ edge A V
  · exact directed hA hB hu d a e
  by_cases f : edge B Y ∨ edge B Z
  · have rev : affine B A Y Z U V := by
      intro z hz
      obtain ⟨u,v,t⟩ := a z hz
      exact ⟨-u,-v,fun k => by linear_combination -(t k)⟩
    have hy := Finset.card_pos.mp (d ▸ Finset.card_pos.mpr hu : 0 < Y.card)
    obtain ⟨l,r⟩ := directed hB hA hy d.symm rev f
    exact ⟨fun z => (l z).symm,fun z => (r z).symm⟩
  rw [not_or] at e f
  exact ⟨fun z => by rw [star hA e.1,star hB f.1,d],fun z => by rw [star hA e.2,star hB f.2,b]⟩
lemma interpolate (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (hu : U.Nonempty) (d : U.card = Y.card) (M : ℕ) (T : Set ℕ) (hi : T.Infinite)
    (he : ∀ k ∈ T, ∃ N : ℕ, ∃ R S : Fin N → Fin N → Prop,
      bonsai_background_copies A U V k R ∧ bonsai_background_copies B Y Z k S ∧
      ∀ m : ℕ, M < m → m ≤ N → bonsai_hook_moment R m = bonsai_hook_moment S m) :
    affine A B U V Y Z := by
  intro z hz
  have hy := Finset.card_pos.mp (d ▸ Finset.card_pos.mpr hu : 0 < Y.card)
  obtain ⟨_,p0,p1,_,pm⟩ := bonsai_forest_transform_data hA U hz
  obtain ⟨_,q0,q1,_,qm⟩ := bonsai_forest_transform_data hB Y hz
  obtain ⟨p,eq⟩ := bonsai_background_high_polynomial hA hB M T hi he z
  refine ⟨0,0,fun k => ?_⟩
  rw [mul_zero,add_zero]
  exact bonsai_polynomial_error_vanishes _ _ (pm hu) (qm hy) p0 q0 (by rw [p1,q1,d]) _ _ p eq k
end
end BonsaiRig

theorem bonsai_background_forest_rigidity {n : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    {U V Y Z : Finset (Fin n)} (hu : U.Nonempty) (d : U.card = Y.card) (b : V.card = Z.card)
    (M : ℕ) (T : Set ℕ) (hi : T.Infinite)
    (he : ∀ k ∈ T, ∃ N : ℕ, ∃ R S : Fin N → Fin N → Prop,
      bonsai_background_copies A U V k R ∧ bonsai_background_copies B Y Z k S ∧
      ∀ m : ℕ, M < m → m ≤ N → bonsai_hook_moment R m = bonsai_hook_moment S m) :
    (∃ f : Fin n → Fin n, Set.BijOn f (↑U) (↑Y) ∧
      ∀ x ∈ U, ∀ y ∈ U, A x y ↔ B (f x) (f y)) ∧
    (∃ g : Fin n → Fin n, Set.BijOn g (↑V) (↑Z) ∧
      ∀ x ∈ V, ∀ y ∈ V, A x y ↔ B (g x) (g y)) := by
  obtain ⟨p,q⟩ := BonsaiRig.separate hA hB hu d b (BonsaiRig.interpolate hA hB hu d M T hi he)
  exact ⟨bonsai_forest_transform_injective hA hB d (fun z _ => p z),
    bonsai_forest_transform_injective hA hB b (fun z _ => q z)⟩
