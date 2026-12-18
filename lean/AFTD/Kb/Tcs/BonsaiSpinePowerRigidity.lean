import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiSpineEndpointDegree
import AFTD.Kb.Tcs.BonsaiTrunkNoInner
import AFTD.Kb.Tcs.BonsaiTrunkGenericParameter
import AFTD.Kb.Tcs.BonsaiMarkedOmissionRay
import AFTD.Kb.Tcs.BonsaiBackgroundForestRigidity
import AFTD.Kb.Tcs.BonsaiForestTransformGenericParameter
import AFTD.Kb.Tcs.BonsaiCommonInnerOfImproper
import AFTD.Kb.Tcs.BonsaiForestFamilySignature
import AFTD.Kb.Tcs.BonsaiForestTransformData
import AFTD.Kb.Tcs.IsBonsaiTransformSignature
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiForestTransform
import AFTD.Kb.Tcs.BonsaiSignatureNoInner
import AFTD.Kb.Tcs.BonsaiPrimitiveEndpointDegree
import AFTD.Kb.Tcs.BonsaiForestFamily
import AFTD.Kb.Tcs.BonsaiForestFamilyEval
import AFTD.Kb.Tcs.Monomial
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_spine_power_rigidity

Topic: combinatorics   Node: 0683f96720fa

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. Allow a fixed chain of almost full subtrees and associated side forests in the marked omission argument. Experiment 66948.

Take equal-sized repeated induced forests U,Y in two rooted ancestor orders on Fin n. Multiply their transforms by x^a, assuming a plus their order is positive. Let P,Q and all entries of lists L,M satisfy forest transform signatures of some orders. From a list, starting at the last entry and moving to the first, replace G initially one by 1+(1+z)fG for entry f. Weight each repeated transform by x^c P G(L) and x^d Q G(M) respectively. If for each positive z and each natural power the integrals on [0,1] of the weights times the corresponding powered transforms agree, then c=d, P=Q and the ordered lists L and M are equal.
-/

namespace BonsaiSpine
open Polynomial BonsaiTrunk
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
local notation "K" => RatFunc ℝ
local notation "R" => Polynomial ℝ
local notation "S" => Polynomial (Polynomial ℝ)
local notation "ι" => algebraMap (Polynomial ℝ) (RatFunc ℝ)

def good (B : S) : Prop :=
  (∃ f : Polynomial ℤ, f.Monic ∧ B.eval 1 = f.map (algebraMap ℤ ℝ)) ∧
  (∃ w : ℝ, w ≠ 0 ∧ B.map (evalRingHom (0:ℝ)) = C w) ∧
  (∃ r : ℕ, B.map (evalRingHom (-1:ℝ)) = (1-X)^r) ∧
  (Bivariate.swap B).leadingCoeff = X^B.natDegree

lemma line {n : ℕ} {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (U : Finset (Fin n)) (hu : U.Nonempty) :
    ∃ k : ℝ, k ≠ 0 ∧ (bonsai_forest_family A U).coeff 1 = C k * X := by
  have l : ∀ T ∈ U.powerset, (U.filter (fun x => ∃ y ∈ T, A x y)).card=1 → T.card=1 := by
    intro T ht c
    have h : T ⊆ U.filter (fun x => ∃ y ∈ T, A x y) := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp ht hx,x,hx,hA.1 _⟩
    have u := Finset.card_le_card h
    have e : T.card ≠ 0 := by
      intro z
      simp [Finset.card_eq_zero.mp z] at c
    omega
  let k := ∑ T ∈ U.powerset, if (U.filter (fun x => ∃ y ∈ T, A x y)).card=1 then (1:ℝ) else 0
  have eq : (bonsai_forest_family A U).coeff 1 = C k * X := by
    unfold k
    rw [bonsai_forest_family,finsetSum_coeff,_root_.map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun T ht => ?_
    rw [coeff_C_mul_X_pow]
    by_cases c : (U.filter (fun x => ∃ y ∈ T, A x y)).card = 1
    · simp [c,l _ ht c]
    rw [if_neg (Ne.symm c),if_neg c,C_0,zero_mul]
  exact ⟨k,fun z => BonsaiFixed.oneCoeff hA hu (by rw [eq,z,C_0,zero_mul]),eq⟩

lemma firstUnit {A P B : S} {k w : ℝ} (hk : k ≠ 0) (lp : P.coeff 1 = C k * X)
    (wz : w ≠ 0) (bz : B.map (evalRingHom (0:ℝ)) = C w)
    (az : A.eval 0 = 0) (ap : A ∣ P-1) (div : derivative A ∣ B) :
    IsUnit ((derivative A).eval 0) := by
  have dv : (derivative A).eval 0 ∣ P.coeff 1 := by
    obtain ⟨q,hq⟩ := ap
    refine ⟨q.eval 0,?_⟩
    have u := congrArg (fun p : S => (derivative p).eval 0) hq
    change (derivative (P-1)).eval 0 = (derivative (A*q)).eval 0 at u
    rw [map_sub,derivative_one,sub_zero,derivative_mul,eval_add,eval_mul,eval_mul,az,zero_mul,add_zero] at u
    simpa [←coeff_zero_eq_eval_zero,coeff_derivative] using u
  rw [lp,((isUnit_iff_ne_zero.mpr hk).map C).dvd_mul_left] at dv
  obtain ⟨q,hq⟩ := dv
  rcases prime_X.irreducible.isUnit_or_isUnit hq with hu | hu
  · exact hu
  have db : (derivative A).eval 0 ∣ B.eval 0 := _root_.map_dvd (evalRingHom 0) div
  have m : X ∣ B.eval 0 := by rw [hq,hu.mul_right_dvd]; exact db
  have z := eval_eq_zero_of_dvd_of_eval_eq_zero m (show (X:R).eval 0 = 0 by simp)
  have v := eval_zero_map (evalRingHom (0:ℝ)) B
  rw [bz,eval_C] at v
  exact (wz (v.trans z)).elim

lemma noInner (P B : S) (d a c : ℕ) (e : Prop)
    (sp : is_bonsai_transform_signature P d e) (sb : good B)
    (hd : 0 < d) (ed : 0 < a ∨ e) (lin : ∃ k : ℝ, k ≠ 0 ∧ P.coeff 1 = C k * X)
    (h u v : K[X]) (hp : X^a * P.map ι = u.comp h)
    (hb : X^c * B.map ι = v.comp h * derivative h) :
    h.natDegree ≤ 1 := by
  by_contra! dh
  obtain ⟨⟨f,mf,bt⟩,⟨w,nw,bz⟩,⟨r,br⟩,bl⟩ := sb
  obtain ⟨k,nk,lk⟩ := lin
  have nz : P.coeff 1 ≠ 0 := by rw [lk]; exact mul_ne_zero (C_ne_zero.mpr nk) X_ne_zero
  by_cases ha : 0 < a
  · obtain ⟨_,p0,p1,pz,_,pt,_⟩ := sp
    obtain ⟨H,h0,dl,dr,y,ny,hm⟩ := clearBoth (X^a * P) (X^c * B)
      (by simp [zero_pow ha.ne']) h u v dh
      (by rw [Polynomial.map_mul,Polynomial.map_pow,map_X,hp])
      (by rw [Polynomial.map_mul,Polynomial.map_pow,map_X,hb])
    obtain ⟨j,z,nz',he⟩ := BonsaiTrunk.monomial P H a d p1 pz pt (avoid H B c r h0 br dr) dl
    obtain ⟨hj,G,hg⟩ := power h dh H y ny hm j z nz' he
    apply adjacent P p0 nz a j hj (u.comp G)
    rw [hp,hg,comp_assoc]
  rw [show a=0 by omega,pow_zero,one_mul] at hp
  obtain ⟨A,az,ap,am,y,ny,ad⟩ := clearBoth (P-1) (X^c*B)
    (by rw [eval_sub,sp.2.1,eval_one,sub_self]) h (u-1) v dh
    (by rw [Polynomial.map_sub,Polynomial.map_one,sub_comp,one_comp,hp])
    (by rw [Polynomial.map_mul,Polynomial.map_pow,map_X,hb])
  have ndiv : ¬ X ∣ derivative A := by
    intro t
    have z : (derivative A).eval 0 = 0 := eval_eq_zero_of_dvd_of_eval_eq_zero t (by simp)
    obtain ⟨q,hq⟩ := ap
    have u := congrArg (fun p : S => (derivative p).eval 0) hq
    change (derivative (P-1)).eval 0 = (derivative (A*q)).eval 0 at u
    rw [map_sub,derivative_one,sub_zero,derivative_mul,eval_add,eval_mul,eval_mul,z,az] at u
    apply nz
    simpa [←coeff_zero_eq_eval_zero,coeff_derivative] using u
  have div : derivative A ∣ B := BonsaiFixed.cancelX c ndiv am
  obtain ⟨q,oq⟩ := isUnit_iff_exists_inv.mp (firstUnit nk lk nw bz az ap div)
  have nq := right_ne_zero_of_mul_eq_one oq
  let H := C q * A
  have edH : derivative H = C q * derivative A := by simp [H]
  have hu : IsUnit (C q : S) :=
    (isUnit_of_dvd_one (show q ∣ 1 from ⟨_,(mul_comm _ _ |>.trans oq).symm⟩)).map C
  have non : ι q * y ≠ 0 := mul_ne_zero (RatFunc.algebraMap_ne_zero nq) ny
  have der : (derivative A).map ι = C y * derivative h := by rw [←derivative_map,ad]; simp
  have eh : (derivative H).map ι = C (ι q * y) * derivative h := by
    rw [edH,Polynomial.map_mul,map_C,der,map_mul,mul_assoc]
  have pos : 0 < h.natDegree := by omega
  have nd : 0 < (derivative H).natDegree := by
    rw [←natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℝ) (derivative H),eh,
      natDegree_C_mul non,natDegree_derivative]
    omega
  have l : BonsaiCenter.linked P (derivative H) := by
    apply BonsaiCenter.lift_link
    rw [eh,hp]
    exact BonsaiCenter.scale (BonsaiCenter.trans (BonsaiCenter.comp u h dh)
      (BonsaiCenter.diff h dh) pos) non
  have ah : H ∣ P-1 := hu.mul_left_dvd.mpr ap
  have t := _root_.map_dvd (evalRingHom 1) ah
  change H.eval 1 ∣ (P-1).eval 1 at t
  rw [eval_sub,eval_one,sp.2.2.1] at t
  have j := bonsai_spine_endpoint_degree B (derivative H) H _ d r w f rfl bt mf bz nw br bl hd
    (by simp [H,az]) (by rw [edH,eval_mul,eval_C,mul_comm,oq]) rfl
    (by rw [edH,hu.mul_left_dvd]; exact div) t
  exact BonsaiCenter.exclude d e sp j nd l (ed.resolve_left ha)

end
end BonsaiSpine



namespace BonsaiSpine
open Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
local notation "K" => RatFunc ℝ
local notation "R" => Polynomial ℝ
local notation "S" => Polynomial (Polynomial ℝ)
local notation "ι" => algebraMap (Polynomial ℝ) (RatFunc ℝ)

def regular (P : S) := ∃ (d : ℕ) (e : Prop), is_bonsai_transform_signature P d e
def shape : List S → S
  | [] => 1
  | P :: L => 1 + C (1+X) * (P * shape L)
def reg (L : List S) := ∀ P ∈ L, regular P

lemma base {P : S} (p : regular P) : P.eval 0 = 1 := by
  obtain ⟨_,_,v⟩ := p
  exact v.2.1
lemma regular.ne {P : S} (p : regular P) : P ≠ 0 := by
  intro z; have h := base p; simp [z] at h
lemma shade (L : List S) : (shape L).map (evalRingHom (-1:ℝ)) = 1 := by
  cases L <;> simp [shape]
lemma shaded (L : List S) : shape L ≠ 0 := by
  intro z; have h := shade L; simp [z] at h
lemma coprime {P : S} (p : regular P) (L : List S) : IsRelPrime P (shape L) := by
  intro D dv dg
  obtain ⟨d,e,_,p0,p1,pz,_,pt,_⟩ := p
  have o : (D.eval 1).eval (-1) ≠ 0 := by
    intro z
    have a : ((shape L).map (evalRingHom (-1:ℝ))).eval 1 = 0 :=
      eval_eq_zero_of_dvd_of_eval_eq_zero
        (map_dvd (mapRingHom (evalRingHom (-1:ℝ))) dg) (by
          change (D.map (evalRingHom (-1:ℝ))).eval 1 = 0
          rw [eval_one_map]; exact z)
    simp [shade] at a
  obtain ⟨k,c,nc,hc⟩ := BonsaiTrunk.monomial P D 0 d p1 pz pt o (by simpa using dv)
  have c0 : k = 0 := by
    by_contra h
    have a := eval_eq_zero_of_dvd_of_eval_eq_zero dv (show D.eval 0 = 0 by simp [hc,zero_pow h])
    exact one_ne_zero (p0.symm.trans a)
  rw [hc,c0,pow_zero,mul_one]
  exact ((isUnit_iff_ne_zero.mpr nc).map C).map C

lemma isolate {P Q : S} (p : regular P) (q : regular Q) (L M : List S)
    (h : P * shape L = Q * shape M) : P=Q ∧ shape L = shape M := by
  have a := (coprime p M).dvd_of_dvd_mul_right
    (show P ∣ Q * shape M by rw [←h]; exact dvd_mul_right _ _)
  have b := (coprime q L).dvd_of_dvd_mul_right
    (show Q ∣ P * shape L by rw [h]; exact dvd_mul_right _ _)
  obtain ⟨D,hd⟩ := a
  have le := natDegree_le_of_dvd b p.ne
  have dn : D ≠ 0 := right_ne_zero_of_mul (hd ▸ q.ne)
  rw [hd,natDegree_mul p.ne dn] at le
  have e := eq_C_of_natDegree_eq_zero (show D.natDegree = 0 by omega)
  have z := base q
  rw [hd,eval_mul,base p,one_mul] at z
  rw [coeff_zero_eq_eval_zero,z,C_1] at e
  rw [e,mul_one] at hd
  exact ⟨hd.symm,mul_left_cancel₀ p.ne (by rwa [hd] at h)⟩

lemma shape_inj (L M : List S) (a : reg L) (b : reg M) (h : shape L = shape M) : L=M := by
  have nz : (C (1+X):S) ≠ 0 := C_ne_zero.mpr (by
    intro g; have e := congrArg (eval 0) g; simp at e)
  induction L generalizing M with
  | nil =>
    cases M with
    | nil => rfl
    | cons Q M =>
      have f := mul_ne_zero nz (mul_ne_zero (b Q (by simp)).ne (shaded M))
      rw [shape,shape] at h; exact (f ((add_left_cancel (h.symm.trans (add_zero _).symm)))).elim
  | cons P L ih =>
    cases M with
    | nil =>
      have f := mul_ne_zero nz (mul_ne_zero (a P (by simp)).ne (shaded L))
      rw [shape,shape] at h; exact (f ((add_left_cancel (h.trans (add_zero _).symm)))).elim
    | cons Q M =>
      rw [shape,shape] at h
      obtain ⟨ep,el⟩ := isolate (a P (by simp)) (b Q (by simp)) L M
        (mul_left_cancel₀ nz (add_left_cancel h))
      have e := ih M (fun p hp => a p (.tail _ hp)) (fun p hp => b p (.tail _ hp)) el
      rw [e,ep]

lemma mul_info {A B : S} (na : A ≠ 0) (nb : B ≠ 0)
    (la : (Bivariate.swap A).leadingCoeff = X^A.natDegree)
    (lb : (Bivariate.swap B).leadingCoeff = X^B.natDegree) :
    (Bivariate.swap (A*B)).leadingCoeff = X^(A*B).natDegree := by
  rw [map_mul,leadingCoeff_mul,la,lb,natDegree_mul na nb,pow_add]

lemma oneAdd (B : S) (nb : B ≠ 0)
    (lb : (Bivariate.swap B).leadingCoeff = X^B.natDegree) :
    (Bivariate.swap (1+C (1+X)*B)).leadingCoeff = X^(1+C (1+X)*B).natDegree := by
  let T := Bivariate.swap B
  have nt : T ≠ 0 := (map_ne_zero_iff _ (AlgEquiv.injective _)).mpr nb
  have lx : (1+X:S).leadingCoeff = 1 := by rw [add_comm,←C_1,leadingCoeff_X_add_C]
  have nd : (1+X:S).natDegree = 1 := by rw [add_comm,←C_1,natDegree_X_add_C]
  have nx : (1+X:S) ≠ 0 := by intro e; simp [e] at nd
  have d : (1:S).degree < ((1+X)*T).degree := degree_lt_degree (by
    rw [natDegree_mul nx nt,nd,natDegree_one]; omega)
  have h : (Bivariate.swap (1+C (1+X)*B)).leadingCoeff = X^B.natDegree := by
    rw [map_add,map_one,map_mul,Bivariate.swap_C,Polynomial.map_add,Polynomial.map_one,map_X,
      leadingCoeff_add_of_degree_lt d,leadingCoeff_mul,lx,one_mul,lb]
  have l : B.natDegree ≤ (1+C (1+X)*B).natDegree := by
    have e : (Bivariate.swap (1+C (1+X)*B)).leadingCoeff.natDegree ≤
        (1+C (1+X)*B).natDegree := BonsaiEndpoint.transpose_bound _ _
    rwa [h,natDegree_X_pow] at e
  have q := le_antisymm (natDegree_add_le_of_degree_le (by simp) (natDegree_C_mul_le _ _)) l
  rw [h,q]

lemma regular.top {P : S} (h : regular P) : (Bivariate.swap P).leadingCoeff = X^P.natDegree := by
  obtain ⟨d,e,v⟩ := h
  rw [v.1]
  exact v.2.2.2.2.2.1

lemma info (L : List S) (h : reg L) :
    (∃ f : Polynomial ℤ, f.Monic ∧ (shape L).eval 1 = f.map (algebraMap ℤ ℝ)) ∧
    (shape L).map (evalRingHom (0:ℝ)) = C ((L.length:ℝ)+1) ∧
    (Bivariate.swap (shape L)).leadingCoeff = X^(shape L).natDegree := by
  have m : (1+X:Polynomial ℤ).Monic := by rw [add_comm,←C_1]; exact monic_X_add_C _
  induction L with
  | nil => exact ⟨⟨1,monic_one,by simp [shape]⟩,by simp [shape],by simp [shape]⟩
  | cons P L ih =>
    obtain ⟨⟨f,mf,bt⟩,bz,bl⟩ := ih (fun p hp => h p (.tail _ hp))
    have a := h P (by simp)
    have nb := a.ne
    have lp := a.top
    obtain ⟨d,e,sp⟩ := a
    refine ⟨⟨1+(1+X)*((1+X)^d*f),?_,?_⟩,?_,?_⟩
    · have t := (m.pow d).mul mf
      apply (m.mul t).add_of_right
      apply degree_lt_degree
      rw [natDegree_mul m.ne_zero t.ne_zero,natDegree_one,
        show (1+X:Polynomial ℤ).natDegree = 1 by rw [add_comm,←C_1,natDegree_X_add_C]]
      omega
    · simp [shape,sp.2.2.1,bt]
    · simp [shape,sp.2.2.2.1,bz]; ring
    rw [shape]
    exact oneAdd _ (mul_ne_zero nb (shaded L)) (mul_info nb (shaded L) lp bl)

lemma total {P : S} (p : regular P) (L : List S) (h : reg L) : good (P * shape L) := by
  have a := mul_info p.ne (shaded L) p.top (info L h).2.2
  obtain ⟨⟨f,mf,bt⟩,bz,_⟩ := info L h
  obtain ⟨d,e,sp⟩ := p
  have m : (1+X:Polynomial ℤ).Monic := by rw [add_comm,←C_1]; exact monic_X_add_C _
  obtain ⟨r,hr⟩ := sp.2.2.2.2.1
  refine ⟨⟨(1+X)^d*f,(m.pow d).mul mf,?_⟩,⟨(L.length:ℝ)+1,by positivity,?_⟩,⟨r,?_⟩,a⟩
  · simp [sp.2.2.1,bt]
  · rw [Polynomial.map_mul,sp.2.2.2.1,bz,one_mul]
  rw [Polynomial.map_mul,hr,shade,mul_one]
end
end BonsaiSpine

namespace BonsaiSpine
open Polynomial BonsaiStem
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
local notation "R" => Polynomial ℝ
local notation "S" => Polynomial (Polynomial ℝ)
local notation "ι" => algebraMap (Polynomial ℝ) (RatFunc ℝ)
lemma generic {n : ℕ} {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (U : Finset (Fin n)) (B : S) (a c : ℕ)
    (hu : U.Nonempty) (sb : good B) (h : 0 < a ∨ BonsaiRig.edge A U) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ z : ℝ, 0 < z → z ∉ bad → ∀ L : R,
      derivative L = X^c * B.map (evalRingHom z) →
      ι X ∈ IntermediateField.adjoin ℝ {ι (X^a * bonsai_forest_transform A U z),ι L} := by
  let P := bonsai_forest_family A U
  let T := X^a * P
  let J := algebraMap (Polynomial (RatFunc ℝ)) (RatFunc (RatFunc ℝ))
  have sp := bonsai_forest_family_signature hA U
  have du : 0 < a+U.card := Nat.add_pos_right _ (Finset.card_pos.mpr hu)
  have td : 0 < (T.map ι).natDegree := by
    have nz : P ≠ 0 := by
      intro z
      have e : P.eval 0 = 1 := sp.2.1
      simp [z] at e
    rw [natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℝ),show T = X^a * P from rfl,
      natDegree_mul (pow_ne_zero _ X_ne_zero) nz,natDegree_X_pow,show P.natDegree = _ from sp.1]
    exact du
  obtain ⟨W,dw⟩ := BonsaiSpecial.primitive (X^c * B)
  have gen : J X ∈ IntermediateField.adjoin (RatFunc ℝ) {J (T.map ι),J (W.map ι)} := by
    by_contra imp
    obtain ⟨H,u,v,dh,ph,vh⟩ := bonsai_common_inner_of_improper _ _ td imp
    have eq := congrArg derivative vh
    rw [derivative_map,dw,Polynomial.map_mul,Polynomial.map_pow,map_X,derivative_comp,mul_comm ((derivative H))] at eq
    unfold T at ph
    rw [Polynomial.map_mul,Polynomial.map_pow,map_X] at ph
    apply dh.not_ge
    exact noInner P B _ _ _ _ sp sb (Finset.card_pos.mpr hu) h (line hA U hu) H u _ ph eq
  have g : BonsaiSpecial.lift X ∈ IntermediateField.adjoin (RatFunc ℝ)
      {BonsaiSpecial.lift T,BonsaiSpecial.lift W} := by
    change J (X.map ι) ∈ IntermediateField.adjoin (RatFunc ℝ) {J (T.map ι),J (W.map ι)}
    rw [map_X]
    exact gen
  obtain ⟨bad,fin,s⟩ := BonsaiSpecial.specialize T W g
  refine ⟨bad,fin,?_⟩
  intro z hz zn L dr
  have te : T.map (evalRingHom z) = X^a * bonsai_forest_transform A U z := by
    unfold T P
    rw [Polynomial.map_mul,Polynomial.map_pow,map_X,bonsai_forest_family_eval]
  have dp : 0 < (T.map (evalRingHom z)).natDegree := by
    rw [te]
    have ft := bonsai_forest_transform_data hA U hz
    have non : bonsai_forest_transform A U z ≠ 0 := fun e => by
      have v := ft.2.1
      simp [e] at v
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) non,natDegree_X_pow,ft.1]
    exact du
  rw [←te]
  by_contra imp
  obtain ⟨H,F,G,dh,p,q⟩ := bonsai_common_inner_of_improper _ _ dp imp
  apply dh.not_ge
  refine BonsaiSpecial.simple (T.map (evalRingHom z)) (W.map (evalRingHom z)) H (s z zn) F G p ?_
  rw [derivative_map,dw,Polynomial.map_mul,Polynomial.map_pow,map_X,←q,dr]

variable {n : ℕ} {A B : Fin n → Fin n → Prop} {U Y : Finset (Fin n)}
def fiber (P : S) (c : ℕ) (z : ℝ) := X^c * P.map (evalRingHom z)
lemma safe (P : S) (h : good P) : P.eval 0 ≠ 0 := by
  obtain ⟨w,nw,bz⟩ := h.2.1
  intro e
  have t := eval_zero_map (evalRingHom (0:ℝ)) P
  rw [bz,eval_C,e,map_zero] at t
  exact nw t
lemma sound (P : S) (h : good P) (c : ℕ) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ z ∉ bad, fiber P c z ≠ 0 := by
  refine ⟨(P.eval 0).roots.toFinset,Finset.finite_toSet _,fun z hz =>
    mul_ne_zero (pow_ne_zero _ X_ne_zero) ?_⟩
  intro e
  apply hz
  have w := eval_zero_map (evalRingHom z) P
  rw [e,eval_zero] at w
  exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots (safe P h)).mpr w.symm))
lemma orient (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (P Q : S) (p : good P) (q : good Q) (a c d : ℕ) (du : U.card=Y.card) (pos : 0<a+U.card)
    (g : (U.Nonempty ∧ (0 < a ∨ BonsaiRig.edge A U)) ∨ (∀ z : ℝ, T A U a z = T B Y a z))
    (eq : ∀ z : ℝ, 0 < z → same (T A U a z) (T B Y a z) (fiber P c z) (fiber Q d z)) :
    X^c * P = X^d * Q := by
  have aux : ∃ bad : Set ℝ, bad.Finite ∧ ∀ z : ℝ, 0 < z → z ∉ bad →
      T A U a z = T B Y a z ∨ ∀ L : R, derivative L = fiber P c z →
        ι X ∈ IntermediateField.adjoin ℝ {ι (T A U a z),ι L} := by
    rcases g with ⟨hu,he⟩|he
    · obtain ⟨bad,fin,k⟩ := generic hA U P a c hu p he
      exact ⟨bad,fin,fun z hz nz => .inr (k z hz nz)⟩
    exact ⟨∅,Set.finite_empty,fun z _ _ => .inl (he z)⟩
  obtain ⟨bad,fin,b⟩ := aux
  obtain ⟨u,fu,l⟩ := sound P p c
  obtain ⟨v,fv,r⟩ := sound Q q d
  apply Polynomial.ext
  intro m
  apply eq_of_infinite_eval_eq
  refine (((Set.Ioi_infinite (0:ℝ)).sdiff fin).sdiff (fu.union fv)).mono ?_
  rintro z ⟨⟨hz,zb⟩,h⟩
  have t : 0 < z := hz
  obtain ⟨_,dn,ep,tp,mp⟩ := data hA U a t
  obtain ⟨_,dm,em,tm,mm⟩ := data hB Y a t
  have w := (separate _ _ _ _ (dn.trans (by rw [du,dm])) (eq z t)
    (mp pos) (mm (by rwa [←du])) (ep.trans em.symm) (by rw [tp,tm,du])
    (l z (fun e => h (.inl e))) (r z (fun e => h (.inr e))) (b z t zb)).2
  have w' : (X^c*P).map (evalRingHom z) = (X^d*Q).map (evalRingHom z) := by
    simp only [Polynomial.map_mul,Polynomial.map_pow,map_X]
    exact w
  simpa only [Set.mem_ofPred_eq,coeff_map,coe_evalRingHom] using congrArg (fun p : R => p.coeff m) w'

lemma powLe {P Q : S} (p : good P) {c d : ℕ} (e : X^c*P=X^d*Q) : d ≤ c := by
  by_contra! h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h.le
  rw [pow_add,mul_assoc] at e
  have t := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) e
  apply safe _ p
  rw [t,eval_mul,eval_pow,eval_X,zero_pow (show j≠0 by omega),zero_mul]
lemma identify (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (P Q : S) (p : good P) (q : good Q) (a c d : ℕ) (du : U.card=Y.card) (pos : 0<a+U.card)
    (eq : ∀ z : ℝ, 0 < z → same (T A U a z) (T B Y a z) (fiber P c z) (fiber Q d z)) :
    c=d ∧ P=Q := by
  have e : X^c*P=X^d*Q := by
    by_cases s : 0<a ∨ BonsaiRig.edge A U
    · by_cases u : U.Nonempty
      · exact orient hA hB P Q p q a c d du pos (.inl ⟨u,s⟩) eq
      have y : Y=∅ := Finset.card_eq_zero.mp (by rw [←du,Finset.not_nonempty_iff_eq_empty.mp u]; rfl)
      refine orient hA hB P Q p q a c d du pos (.inr ?_) eq
      intro z; simp [T,Finset.not_nonempty_iff_eq_empty.mp u,y,bonsai_forest_transform]
    by_cases t : BonsaiRig.edge B Y
    · have yn : Y.Nonempty := by obtain ⟨x,hx,_⟩ := t; exact ⟨x,hx⟩
      exact (orient hB hA Q P q p a d c du.symm (by rwa [←du]) (.inl ⟨yn,.inr t⟩)
        (fun z hz m => (eq z hz m).symm)).symm
    refine orient hA hB P Q p q a c d du pos (.inr ?_) eq
    intro z
    rw [T,T,BonsaiRig.star hA (not_or.mp s).2,BonsaiRig.star hB t,du]
  have a := le_antisymm (powLe q e.symm) (powLe p e)
  subst d
  exact ⟨rfl,mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) e⟩
end
end BonsaiSpine

theorem bonsai_spine_power_rigidity {n : ℕ} {A B : Fin n → Fin n → Prop}
    (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (U Y : Finset (Fin n)) (a c d : ℕ) (sz : U.card = Y.card) (pos : 0 < a+U.card)
    (P Q : Polynomial (Polynomial ℝ)) (L M : List (Polynomial (Polynomial ℝ)))
    (p : ∃ k e, is_bonsai_transform_signature P k e)
    (q : ∃ k e, is_bonsai_transform_signature Q k e)
    (l : ∀ R ∈ L, ∃ k e, is_bonsai_transform_signature R k e)
    (m : ∀ R ∈ M, ∃ k e, is_bonsai_transform_signature R k e) :
    let fold := fun T : List (Polynomial (Polynomial ℝ)) =>
      T.foldr (fun f g => 1+Polynomial.C (1+Polynomial.X) * (f*g)) 1
    (∀ z : ℝ, 0 < z → ∀ j : ℕ,
      (∫ x in (0:ℝ)..1, x^c * ((P * fold L).map (Polynomial.evalRingHom z)).eval x *
        (x^a * (bonsai_forest_transform A U z).eval x)^j) =
      (∫ x in (0:ℝ)..1, x^d * ((Q * fold M).map (Polynomial.evalRingHom z)).eval x *
        (x^a * (bonsai_forest_transform B Y z).eval x)^j)) →
    c=d ∧ P=Q ∧ L=M := by
  intro fold h
  have f (L) : fold L = BonsaiSpine.shape L := by
    induction L with
    | nil => rfl
    | cons p L ih => simp only [fold,List.foldr_cons,BonsaiSpine.shape] at ih ⊢; rw [ih]
  rw [f,f] at h
  obtain ⟨e,g⟩ := BonsaiSpine.identify ha hb _ _ (BonsaiSpine.total p L l)
    (BonsaiSpine.total q M m) a c d sz pos (fun z hz j => by
      simpa only [BonsaiSpine.fiber,BonsaiStem.T,Polynomial.eval_mul,Polynomial.eval_pow,
        Polynomial.eval_X] using h z hz j)
  obtain ⟨w,u⟩ := BonsaiSpine.isolate p q L M g
  exact ⟨e,w,BonsaiSpine.shape_inj _ _ l m u⟩
