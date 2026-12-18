import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiForestTransform
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiCommonInnerOfImproper
import AFTD.Kb.Tcs.BonsaiSignatureNoInner
import AFTD.Kb.Tcs.BonsaiForestFamily
import AFTD.Kb.Tcs.BonsaiForestFamilySignature
import AFTD.Kb.Tcs.BonsaiForestFamilyEval
import AFTD.Kb.Tcs.IsBonsaiTransformSignature
import AFTD.Kb.Tcs.Monomial
import AFTD.Kb.Tcs.C

/-!
# bonsai_forest_transform_generic_parameter

Topic: combinatorics   Node: 106a93c17030

Provenance: helper lemma. For OP-3598, arXiv:2612.18870 Conjecture 6.9. Experiment 66511 tests common fibers at z=1 in the fixed-background extension.

Let U and V be two forests induced in a rooted ancestor order, with U nonempty and at least one comparable pair of distinct vertices inside U or inside V. Outside a finite exceptional set of positive real z, the transform of U and any polynomial primitive of the transform of V have no common polynomial right factor of degree greater than one.
-/

open Polynomial
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
namespace BonsaiSpecial
open Polynomial
noncomputable section
local notation "K" => RatFunc ℝ
local notation "R" => Polynomial ℝ
local notation "S" => Polynomial (Polynomial ℝ)
local notation "ι" => algebraMap (Polynomial ℝ) (RatFunc ℝ)
local notation "φ" => algebraMap (Polynomial (RatFunc ℝ)) (RatFunc (RatFunc ℝ))

lemma primitive (B : S) : ∃ W : S, derivative W = B := by
  induction B using Polynomial.induction_on' with
  | add a b ia ib =>
    obtain ⟨A,rfl⟩ := ia
    obtain ⟨B,rfl⟩ := ib
    exact ⟨A+B,map_add _ _ _⟩
  | monomial m a =>
    have e : IsUnit ((m:R)+1) := by
      have h : IsUnit ((m:ℝ)+1) := isUnit_iff_ne_zero.mpr (by positivity)
      simpa using h.map (C : ℝ →+* R)
    obtain ⟨t,ht⟩ := e.dvd (a := a)
    exact ⟨monomial (m+1) t,by rw [derivative_monomial_succ,mul_comm,←ht]⟩

def regular (P W A : S) : Prop :=
  ∀ z : ℝ, ι (A.map (evalRingHom z)) ∈ IntermediateField.adjoin ℝ
    {ι (P.map (evalRingHom z)),ι (W.map (evalRingHom z))}

lemma regularC (P W : S) (a : R) : regular P W (C a) := by
  intro z
  rw [map_C,show ι (C ((evalRingHom z) a)) = algebraMap ℝ (RatFunc ℝ) ((evalRingHom z) a)
    from (IsScalarTower.algebraMap_apply ℝ (Polynomial ℝ) (RatFunc ℝ) _).symm]
  exact IntermediateField.algebraMap_mem _ _

lemma regularAdd {P W A B : S} (a : regular P W A) (b : regular P W B) :
    regular P W (A+B) := by
  intro z
  rw [Polynomial.map_add,map_add]
  exact add_mem (a z) (b z)

lemma regularMul {P W A B : S} (a : regular P W A) (b : regular P W B) :
    regular P W (A*B) := by
  intro z
  rw [Polynomial.map_mul,map_mul]
  exact mul_mem (a z) (b z)

def lift : S →+* RatFunc (RatFunc ℝ) := φ |>.comp (mapRingHom ι)

lemma lift_inj : Function.Injective lift :=
  (RatFunc.algebraMap_injective (RatFunc ℝ)).comp (Polynomial.map_injective ι
    (RatFunc.algebraMap_injective ℝ))

lemma fraction (P W : S) (t : RatFunc (RatFunc ℝ))
    (ht : t ∈ IntermediateField.adjoin K {lift P,lift W}) :
    ∃ A B : S, regular P W A ∧ regular P W B ∧ lift B ≠ 0 ∧ t = lift A / lift B := by
  have o : regular P W 1 := by simpa using regularC P W 1
  induction ht using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases (show x = lift P ∨ x = lift W by simpa using hx) with rfl|rfl
    · exact ⟨P,1,fun z => IntermediateField.subset_adjoin _ _ (by simp),o,by simp,by simp⟩
    exact ⟨W,1,fun z => IntermediateField.subset_adjoin _ _ (by simp),o,by simp,by simp⟩
  | algebraMap x =>
    have e (a : R) : lift (C a) = algebraMap K (RatFunc K) (ι a) := by
      change φ ((C a).map ι) = _
      rw [map_C]
      exact (IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) _).symm
    refine ⟨C x.num,C x.denom,regularC _ _ _,regularC _ _ _,?_,?_⟩
    · rw [e]
      exact (map_ne_zero_iff _ (algebraMap K (RatFunc K)).injective).mpr
        (RatFunc.algebraMap_ne_zero x.denom_ne_zero)
    rw [e,e,←map_div₀,RatFunc.num_div_denom]
  | add x y _ _ ix iy =>
    obtain ⟨a,b,ra,rb,hb,rfl⟩ := ix
    obtain ⟨c,d,rc,rd,hd,rfl⟩ := iy
    exact ⟨a*d+b*c,b*d,regularAdd (regularMul ra rd) (regularMul rb rc),regularMul rb rd,
      by rw [map_mul]; exact mul_ne_zero hb hd, by simp only [map_add,map_mul,div_add_div _ _ hb hd]⟩
  | mul x y _ _ ix iy =>
    obtain ⟨a,b,ra,rb,hb,rfl⟩ := ix
    obtain ⟨c,d,rc,rd,hd,rfl⟩ := iy
    exact ⟨a*c,b*d,regularMul ra rc,regularMul rb rd,by rw [map_mul]; exact mul_ne_zero hb hd,
      by rw [map_mul,map_mul,div_mul_div_comm]⟩
  | inv x _ ix =>
    obtain ⟨a,b,ra,rb,hb,rfl⟩ := ix
    by_cases h : lift a = 0
    · exact ⟨a,1,ra,o,by simp,by simp [h]⟩
    exact ⟨b,a,rb,ra,h,by rw [inv_div]⟩
lemma specialize (P W : S) (gen : lift X ∈ IntermediateField.adjoin K {lift P,lift W}) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ z ∉ bad, ι X ∈ IntermediateField.adjoin ℝ
      {ι (P.map (evalRingHom z)),ι (W.map (evalRingHom z))} := by
  obtain ⟨A,B,ra,rb,hb,ab⟩ := fraction P W _ gen
  have eq : X * B = A := lift_inj (by rw [map_mul]; exact (eq_div_iff hb).mp ab)
  have nz : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun z => hb (by rw [z,map_zero]))
  refine ⟨_,finite_setOfPred_isRoot nz,?_⟩
  intro z hz
  let f := evalRingHom z
  have ne : B.map f ≠ 0 := by
    intro e
    apply hz
    change f (B.coeff B.natDegree) = 0
    rw [←coeff_map,e,coeff_zero]
  have ident : ι X = ι (A.map f) / ι (B.map f) := by
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero ne),←eq,Polynomial.map_mul,map_X,map_mul]
  rw [ident]
  exact div_mem (ra z) (rb z)

lemma comp_mem (E : IntermediateField ℝ K) (h : R) (hh : ι h ∈ E) (p : R) :
    ι (p.comp h) ∈ E := by
  induction p using Polynomial.induction_on' with
  | add a b ia ib =>
    rw [add_comp,map_add]
    exact add_mem ia ib
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,map_mul,map_pow]
    apply mul_mem _ (pow_mem hh _)
    rw [show ι (C a) = algebraMap ℝ K a from (IsScalarTower.algebraMap_apply ℝ R K a).symm]
    exact IntermediateField.algebraMap_mem E a

lemma simple (P W : R) (h : R)
    (gen : ι X ∈ IntermediateField.adjoin ℝ {ι P,ι W})
    (u v : R) (ep : P = u.comp h) (ed : derivative W = derivative (v.comp h)) :
    h.natDegree ≤ 1 := by
  let E := IntermediateField.adjoin ℝ {ι h}
  have hh : ι h ∈ E := IntermediateField.subset_adjoin _ _ (by simp)
  have a : ι P ∈ E := ep.symm ▸ comp_mem E h hh u
  have b : ι W ∈ E := by
    have t := eq_C_of_derivative_eq_zero (p := W-v.comp h) (by rw [map_sub,ed,sub_self])
    have k : ι (W-v.comp h) ∈ E := by
      rw [t]
      exact IntermediateField.algebraMap_mem E _
    rw [map_sub] at k
    simpa using add_mem k (comp_mem E h hh v)
  have sub : IntermediateField.adjoin ℝ {ι P,ι W} ≤ E :=
    IntermediateField.adjoin_le_iff.mpr (by simp [Set.insert_subset_iff,a,b])
  have ex : ι X ∈ E := sub gen
  have l : IntermediateField.adjoin ℝ {ι X} ≤ E :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ex)
  have t := IntermediateField.finrank_dvd_of_le_left l
  unfold E at t
  rw [RatFunc.finrank_eq_max_natDegree,RatFunc.finrank_eq_max_natDegree,
    RatFunc.num_algebraMap,RatFunc.denom_algebraMap,RatFunc.num_algebraMap,
    RatFunc.denom_algebraMap,natDegree_X,natDegree_one,max_eq_left (Nat.zero_le _),
    max_eq_left (Nat.zero_le _)] at t
  exact (Nat.eq_one_of_dvd_one t).le

end
end BonsaiSpecial

theorem bonsai_forest_transform_generic_parameter {n : ℕ} {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (U V : Finset (Fin n)) (hu : U.Nonempty)
    (edge : (∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ A x y) ∨
      (∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ A x y)) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ z : ℝ, 0 < z → z ∉ bad →
      ∀ R H P Q : Polynomial ℝ,
        Polynomial.derivative R = bonsai_forest_transform A V z →
        bonsai_forest_transform A U z = P.comp H → R = Q.comp H → H.natDegree ≤ 1 := by
  let P := bonsai_forest_family A U
  let B := bonsai_forest_family A V
  let i := algebraMap (Polynomial ℝ) (RatFunc ℝ)
  let j := algebraMap (Polynomial (RatFunc ℝ)) (RatFunc (RatFunc ℝ))
  have a := bonsai_forest_family_signature hA U
  have b := bonsai_forest_family_signature hA V
  have hd := Finset.card_pos.mpr hu
  obtain ⟨W,dw⟩ := BonsaiSpecial.primitive B
  have gen : j X ∈ IntermediateField.adjoin (RatFunc ℝ) {j (P.map i),j (W.map i)} := by
    by_contra imp
    have dp : 0 < (P.map i).natDegree := by
      rw [natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℝ),show P.natDegree = _ from a.1]
      exact hd
    obtain ⟨h,u,v,dh,ph,vh⟩ := bonsai_common_inner_of_improper _ _ dp imp
    have eq := congrArg derivative vh
    rw [derivative_map,dw,derivative_comp,mul_comm] at eq
    exact dh.not_ge (bonsai_signature_no_inner P B _ _ _ _ a b hd edge h u _ ph eq)
  have g : BonsaiSpecial.lift X ∈ IntermediateField.adjoin (RatFunc ℝ)
      {BonsaiSpecial.lift P,BonsaiSpecial.lift W} := by
    change j (X.map i) ∈ IntermediateField.adjoin (RatFunc ℝ) {j (P.map i),j (W.map i)}
    rw [map_X]
    exact gen
  obtain ⟨bad,fin,s⟩ := BonsaiSpecial.specialize P W g
  refine ⟨bad,fin,?_⟩
  intro z hz zn R H F G dr pf rg
  refine BonsaiSpecial.simple (P.map (evalRingHom z)) (W.map (evalRingHom z)) H (s z zn) F G ?_ ?_
  · unfold P; rw [bonsai_forest_family_eval]; exact pf
  rw [derivative_map,dw,←rg,dr]
  exact bonsai_forest_family_eval A V z
