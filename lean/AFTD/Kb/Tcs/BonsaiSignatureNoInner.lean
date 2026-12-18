import AFTD.Prelude
import AFTD.Kb.Tcs.IsBonsaiTransformSignature
import AFTD.Kb.Tcs.BonsaiPrimitiveEndpointDegree
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_signature_no_inner

Topic: combinatorics   Node: 942fa46ca95b

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 and the hook formulation of Corollary 7.7. Used for reconstruction under repeated forest grafting with a fixed background.

Let P and B satisfy the transform signatures of orders d and b, with d positive and at least one edge indicator true. If over the rational function field in z one has P=u composed with h and B=(v composed with h) times the derivative of h, then h has degree at most one.
-/

open Polynomial
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
namespace BonsaiCenter
open Polynomial
noncomputable section
variable {F : Type} [Field F] [CharZero F]
def linked {S : Type} [CommRing S] (p q : S[X]) : Prop :=
  (q.natDegree : S) * p.nextCoeff * q.leadingCoeff =
    (p.natDegree : S) * q.nextCoeff * p.leadingCoeff

lemma nextMul (p q : F[X]) :
    (p*q).nextCoeff = p.leadingCoeff * q.nextCoeff + p.nextCoeff * q.leadingCoeff := by
  rw [←coeff_one_reverse,reverse_mul_of_domain,mul_coeff_one,coeff_zero_reverse,
    coeff_zero_reverse,coeff_one_reverse,coeff_one_reverse]

lemma nextPow (p : F[X]) (m : ℕ) :
    (p^m).nextCoeff * p.leadingCoeff = (m:F) * p.nextCoeff * (p^m).leadingCoeff := by
  induction m with
  | zero => simp [nextCoeff]
  | succ m ih =>
    rw [pow_succ,nextMul,leadingCoeff_mul,Nat.cast_succ]
    linear_combination p.leadingCoeff * ih

lemma comp (p h : F[X]) (dh : 1 < h.natDegree) : linked (p.comp h) h := by
  by_cases e : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero e,C_comp]
    simp [linked,nextCoeff]
  have a : 0 < h.natDegree := by omega
  have b : 0 < (p.comp h).natDegree := by rw [natDegree_comp]; exact Nat.mul_pos (by omega) a
  have dn : p.eraseLead.natDegree < p.natDegree := by
    rcases p.eraseLead_natDegree_lt_or_eraseLead_eq_zero with t|t
    · exact t
    rw [t,natDegree_zero]; omega
  have lt : (p.eraseLead.comp h).natDegree < (p.comp h).natDegree - 1 := by
    rw [natDegree_comp,natDegree_comp]
    have t := Nat.mul_le_mul_right h.natDegree (show p.eraseLead.natDegree + 1 ≤ p.natDegree from dn)
    rw [Nat.add_mul,one_mul] at t
    omega
  have ad : p.comp h = p.eraseLead.comp h + C p.leadingCoeff * h^p.natDegree := by
    conv_lhs => rw [←p.eraseLead_add_C_mul_X_pow,add_comp,mul_comp,C_comp,pow_comp,X_comp]
  have eq : (p.comp h).nextCoeff = p.leadingCoeff * (h^p.natDegree).nextCoeff := by
    rw [nextCoeff_of_natDegree_pos b]
    conv_lhs => lhs; rw [ad]
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt lt,zero_add,coeff_C_mul,
      nextCoeff_of_natDegree_pos (by rw [natDegree_pow]; exact Nat.mul_pos (by omega) a),
      natDegree_pow,natDegree_comp]
  unfold linked
  rw [eq,leadingCoeff_comp a.ne',natDegree_comp,Nat.cast_mul]
  have pow := nextPow h p.natDegree
  rw [leadingCoeff_pow] at pow
  linear_combination (h.natDegree:F) * p.leadingCoeff * pow

lemma trans {p h q : F[X]} (ph : linked p h) (hq : linked h q)
    (a : 0 < h.natDegree) : linked p q := by
  have nz : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by intro z; simp [z] at a)
  unfold linked at *
  apply mul_left_cancel₀ (mul_ne_zero (show (h.natDegree:F) ≠ 0 by exact_mod_cast a.ne') nz)
  linear_combination (q.natDegree:F) * q.leadingCoeff * ph + (p.natDegree:F) * p.leadingCoeff * hq

lemma mul {p q : F[X]} (l : linked p q) (np : p ≠ 0) (nq : q ≠ 0) : linked (p*q) q := by
  unfold linked at *
  rw [nextMul,leadingCoeff_mul,natDegree_mul np nq,Nat.cast_add]
  linear_combination q.leadingCoeff * l

lemma diff (h : F[X]) (dh : 1 < h.natDegree) : linked h (derivative h) := by
  have t : 0 < (derivative h).natDegree := by rw [natDegree_derivative]; omega
  have s : 0 < h.natDegree := by omega
  unfold linked
  rw [leadingCoeff_derivative,nextCoeff_of_natDegree_pos t,coeff_derivative,
    show (derivative h).natDegree-1+1 = h.natDegree-1 by rw [natDegree_derivative]; omega,
    ←Nat.cast_succ, show ((derivative h).natDegree - 1).succ = (derivative h).natDegree by omega,nextCoeff_of_natDegree_pos s]
  ring

lemma scale {p h : F[X]} (l : linked p h) {a : F} (ha : a ≠ 0) :
    linked p (C a * h) := by
  unfold linked at *
  rw [natDegree_C_mul ha,leadingCoeff_mul,leadingCoeff_C,nextCoeff_C_mul]
  linear_combination a * l

local notation "K" => RatFunc ℝ
local notation "R" => Polynomial ℝ
local notation "S" => Polynomial (Polynomial ℝ)
local notation "ι" => algebraMap (Polynomial ℝ) (RatFunc ℝ)

lemma lift_link {p h : S} (l : linked (p.map ι) (h.map ι)) : linked p h := by
  have inj := RatFunc.algebraMap_injective ℝ
  unfold linked at *
  apply inj
  simpa only [map_mul,map_natCast,natDegree_map_eq_of_injective inj,
    leadingCoeff_map_of_injective inj,nextCoeff_map inj] using l
lemma clear (p : K[X]) (np : p ≠ 0) :
    ∃ A : S, A.IsPrimitive ∧ ∃ a : K, a ≠ 0 ∧ A.map ι = C a * p := by
  let M := nonZeroDivisors (Polynomial ℝ)
  let A := IsLocalization.integerNormalization M p
  obtain ⟨b,hb,(e : A.map ι = b • p)⟩ := IsLocalization.integerNormalization_spec M p
  have na : A ≠ 0 := IsFractionRing.integerNormalization_eq_zero_iff.not.mpr np
  have nc : ι A.content ≠ 0 := RatFunc.algebraMap_ne_zero (content_eq_zero_iff.not.mpr na)
  have nb : ι b ≠ 0 := RatFunc.algebraMap_ne_zero (nonZeroDivisors.ne_zero hb)
  refine ⟨A.primPart,A.isPrimitive_primPart,(ι A.content)⁻¹ * ι b,mul_ne_zero (inv_ne_zero nc) nb,?_⟩
  conv_lhs at e => rw [A.eq_C_content_mul_primPart,Polynomial.map_mul,map_C]
  rw [map_mul,mul_assoc,←Polynomial.smul_eq_C_mul (ι b),algebraMap_smul,←e,←mul_assoc,←map_mul,
    inv_mul_cancel₀ nc,map_one,one_mul]

lemma primDeriv (A : S) (pa : A.IsPrimitive) (e : A.eval 0 = 0) :
    (derivative A).IsPrimitive := by
  intro r hr
  apply pa
  rw [C_dvd_iff_dvd_coeff] at hr ⊢
  rintro (_|n)
  · rw [coeff_zero_eq_eval_zero,e]; exact dvd_zero _
  specialize hr n
  rw [coeff_derivative] at hr
  have a : IsUnit ((n:R)+1) := by
    have h : IsUnit ((n:ℝ)+1) := isUnit_iff_ne_zero.mpr (by positivity)
    simpa using h.map (C : ℝ →+* R)
  exact (a.dvd_mul_right).mp hr

lemma factor {B P : S} (b : B.eval 0 = 1) (p : P.eval 0 = 1)
    (h f g : K[X]) (dh : 1 < h.natDegree) (pf : P.map ι = f.comp h)
    (bg : B.map ι = g.comp h * derivative h) :
    ∃ H : S, H.eval 0 = 0 ∧ (derivative H).eval 0 = 1 ∧
      derivative H ∣ B ∧ H ∣ P-1 ∧ 0 < (derivative H).natDegree ∧
      linked P (derivative H) ∧ linked B (derivative H) := by
  have ni : derivative h ≠ 0 := derivative_ne_zero.mpr (by omega)
  have nx : h - C (h.eval 0) ≠ 0 := by
    intro z
    apply ni
    simpa using congrArg derivative z
  obtain ⟨A,pa,a,na,am⟩ := clear _ nx
  have az : A.eval 0 = 0 := by
    apply RatFunc.algebraMap_injective ℝ
    rw [←eval_zero_map,am]; simp
  have ad : (derivative A).map ι = C a * derivative h := by
    rw [←derivative_map,am]; simp
  have div : derivative A ∣ B := by
    apply (primDeriv A pa az).dvd_of_fraction_map_dvd_fraction_map («K» := RatFunc ℝ)
    rw [ad,bg]
    rw [IsUnit.mul_left_dvd (IsUnit.map C (isUnit_iff_ne_zero.mpr na))]
    exact dvd_mul_left _ _
  have ap : A ∣ P-1 := by
    apply pa.dvd_of_fraction_map_dvd_fraction_map («K» := RatFunc ℝ)
    rw [am,Polynomial.map_sub,Polynomial.map_one,pf]
    rw [IsUnit.mul_left_dvd (IsUnit.map C (isUnit_iff_ne_zero.mpr na))]
    have dv := sub_dvd_eval_sub h (C (h.eval 0)) (f.map C)
    rw [←eval₂_eq_eval_map,←eval₂_eq_eval_map] at dv
    change h - C (h.eval 0) ∣ f.comp h - f.comp (C (h.eval 0)) at dv
    rw [comp_C,←eval_comp,←pf,eval_zero_map,p,map_one,C_1] at dv
    rwa [←pf]
  obtain ⟨G,hg⟩ := div
  have o := b
  rw [hg,eval_mul] at o
  let H := C (G.eval 0) * A
  have ed : derivative H = C (G.eval 0) * derivative A := by simp [H]
  have hu : IsUnit (C (G.eval 0) : S) := (isUnit_of_dvd_one (show G.eval 0 ∣ 1 from ⟨_,(mul_comm _ _ |>.trans o).symm⟩)).map C
  have ne : B.map ι ≠ 0 := by
    intro z
    have hz := eval_zero_map ι B
    rw [z,b,eval_zero,map_one] at hz
    exact zero_ne_one hz
  have ng : g.comp h ≠ 0 := left_ne_zero_of_mul (bg ▸ ne)
  have nk : ι (G.eval 0) * a ≠ 0 :=
    mul_ne_zero (RatFunc.algebraMap_ne_zero (right_ne_zero_of_mul_eq_one o)) na
  have eh : (derivative H).map ι = C (ι (G.eval 0) * a) * derivative h := by
    rw [ed,Polynomial.map_mul,map_C,ad,map_mul,mul_assoc]
  have pos : 0 < h.natDegree := by omega
  refine ⟨H,by simp [H,az],by rw [ed,eval_mul,eval_C,mul_comm,o],?_,?_,?_,?_,?_⟩
  · rw [ed,hu.mul_left_dvd]; exact ⟨G,hg⟩
  · exact hu.mul_left_dvd.mpr ap
  · rw [←natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℝ) (derivative H),eh,
      natDegree_C_mul nk,natDegree_derivative]
    omega
  · apply lift_link
    rw [eh,pf]
    exact scale (trans (comp f h dh) (diff h dh) pos) nk
  · apply lift_link
    rw [eh,bg]
    exact scale (mul (trans (comp g h dh) (diff h dh) pos) ng ni) nk
lemma exclude {p D : S} (d : ℕ) (edge : Prop)
    (hs : is_bonsai_transform_signature p d edge)
    (hD : D.map (evalRingHom (-1:ℝ)) = (1-X)^D.natDegree)
    (dn : 0 < D.natDegree) (l : linked p D) : ¬ edge := by
  intro ed
  obtain ⟨pd,p0,_,_,_,_,i,j,_,lit,eq⟩ := hs
  have lt := lit ed
  have lp : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by intro z; simp [z] at p0)
  have r : (D.natDegree:R) * ((i:R) * (1+X) + (j:R) * (X:R)) * D.leadingCoeff =
      (d:R) * D.nextCoeff * (X*(1+X)) := by
    unfold linked at l
    rw [pd] at l
    apply mul_right_cancel₀ lp
    linear_combination (X*(1+X)) * l - (D.natDegree:R) * D.leadingCoeff * eq
  let f := evalRingHom (-1:ℝ)
  have dm : (D.map f).natDegree = D.natDegree := by
    rw [hD,natDegree_pow,show (1-X:R) = -(X-C 1) by simp,natDegree_neg,natDegree_X_sub_C,mul_one]
  have nz : f D.leadingCoeff ≠ 0 := by
    rw [leadingCoeff,←coeff_map,←dm,coeff_natDegree,leadingCoeff_ne_zero]
    intro z
    rw [z,natDegree_zero] at dm
    omega
  have nd : (D.natDegree:ℝ) ≠ 0 := by exact_mod_cast dn.ne'
  have j0 : j = 0 := by
    have t := congrArg f r
    simp [f] at t
    have nz' : D.leadingCoeff.eval (-1) ≠ 0 := nz
    simpa [nz',show D.natDegree ≠ 0 from dn.ne'] using t
  rw [j0,Nat.cast_zero,zero_mul,add_zero] at r
  have rr : (D.natDegree:R) * (i:R) * D.leadingCoeff = (d:R) * D.nextCoeff * X := by
    apply mul_right_cancel₀ (show (1+X:R) ≠ 0 by
      intro z
      have t := congrArg (eval 0) z
      simp at t)
    linear_combination r
  have v := nextPow (1-X:R) D.natDegree
  have a : leadingCoeff (1-X:R) = -1 := by
    rw [show (1-X:R) = -(X-C 1) by simp,leadingCoeff_neg,leadingCoeff_X_sub_C]
  have b : nextCoeff (1-X:R) = 1 := by
    have w : natDegree (1-X:R) = 1 := by
      rw [show (1-X:R) = -(X-C 1) by simp,natDegree_neg,natDegree_X_sub_C]
    rw [nextCoeff_of_natDegree_pos (by omega),w]
    simp [coeff_zero_eq_eval_zero]
  rw [a,b,←hD,nextCoeff_map_of_leadingCoeff_ne_zero f nz,
    leadingCoeff_map_of_leadingCoeff_ne_zero f nz] at v
  have t := congrArg f rr
  simp only [map_mul,map_natCast,show f X = -1 by simp [f]] at t
  have same : (i:ℝ) = d := by
    apply mul_left_cancel₀ nd
    apply mul_right_cancel₀ nz
    linear_combination t + (d:ℝ) * v
  exact lt.ne (by exact_mod_cast same)
end
end BonsaiCenter

theorem bonsai_signature_no_inner (P B : Polynomial (Polynomial ℝ)) (d b : ℕ) (e f : Prop)
    (sp : is_bonsai_transform_signature P d e) (sb : is_bonsai_transform_signature B b f)
    (hd : 0 < d) (edge : e ∨ f)
    (h u v : Polynomial (RatFunc ℝ))
    (hp : P.map (algebraMap (Polynomial ℝ) (RatFunc ℝ)) = u.comp h)
    (hb : B.map (algebraMap (Polynomial ℝ) (RatFunc ℝ)) = v.comp h * Polynomial.derivative h) :
    h.natDegree ≤ 1 := by
  by_contra! high
  obtain ⟨H,h0,h1,div,ap,nd,l,r⟩ :=
    BonsaiCenter.factor sb.2.1 sp.2.1 h u v high hp hb
  have a := _root_.map_dvd (evalRingHom 1) ap
  change H.eval 1 ∣ (P-1).eval 1 at a
  rw [eval_sub,eval_one,sp.2.2.1] at a
  have j := bonsai_primitive_endpoint_degree B _ H b d f sb hd h0 h1 rfl div a
  exact edge.elim (BonsaiCenter.exclude d e sp j nd l) (BonsaiCenter.exclude b f sb j nd r)
