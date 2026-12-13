import AFTD.Prelude
import AFTD.Kb.Tcs.LuPeriodicRatio
import AFTD.Kb.Tcs.LuDyadicLift
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LuMatrixOrbit
import AFTD.Kb.Tcs.LuSpliceValid
import AFTD.Kb.Tcs.LuGirthSmoothParts
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_ratio_substitution

Topic: graphs   Node: 6e46c7e7a0c9

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

Let F be a field with 2 nonzero. Suppose there is a length m ≥ 2 palindromic list of nonzero weights with pure trace (LUSplice.Symmetric F m). Let u be a nonempty list of nonzero weights c_i whose reverse matrix product LUJac.P X u has trace X to its length. Assume c_i=r_i(x−r_{i+1}) for a cyclic list of field elements r_i and some nonzero x in F. Then there is a list of nonzero weights of length m times the length of u with pure trace (LUJac.Valid).
-/

namespace LUThick
open Polynomial LUJac
variable {F E : Type} [Field F] [Field E]
noncomputable section

lemma scale_aux (w : List F) (k : F) (a : E) (t : F[X])
    (f g : F[X] →+* E[X]) (hc : ∀ c, f (C c)=g (C c))
    (ha : C a * f X = g t) (hk : g (C k)=C a*C a) :
    g.mapMatrix (P t (w.map (k*·))) * diag a =
      (C a)^w.length • (diag a * f.mapMatrix (P X w)) := by
  induction w with
  | nil => simp [P]
  | cons c w ih =>
    have he : g.mapMatrix (M t (k*c)) * diag a = C a • (diag a * f.mapMatrix (M X c)) := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [LUJac.M,diag,RingHom.mapMatrix_apply,Matrix.mul_apply,Matrix.vecMul,dotProduct,
          Fin.sum_univ_two,hc,hk,← ha] <;> ring
    rw [List.map_cons,P,P,map_mul,map_mul,Matrix.mul_assoc,he,Matrix.mul_smul,
      ← Matrix.mul_assoc,ih,Matrix.smul_mul,smul_smul,List.length_cons,pow_succ',Matrix.mul_assoc]

lemma scale_trace {w : List F} (hw : (P X w).trace = X^w.length)
    (k : F) (hk : k ≠ 0) (t : F[X]) : (P t (w.map (k*·))).trace=t^w.length := by
  let E := AlgebraicClosure F
  let j : F →+* E := algebraMap F E
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (j k) (by decide : 0 < 2)
  have he : j k ≠ 0 := by simpa using j.injective.ne hk
  have h0 : a ≠ 0 := fun h => he (by rw [← ha,h];simp)
  let g := mapRingHom j
  let f := eval₂RingHom (C.comp j) (C (a⁻¹)*g t)
  have hc : ∀ c, f (C c)=g (C c) := by simp [f,g]
  have ha' : C a * f X = g t := by
    rw [show f X = C (a⁻¹)*g t by simp [f],← mul_assoc,← map_mul,mul_inv_cancel₀ h0,map_one,one_mul]
  have hk' : g (C k)=C a*C a := by simp [g,← ha,pow_two]
  have hs := scale_aux w k a t f g hc ha' hk'
  rw [← Matrix.mul_smul] at hs
  have hd : (diag a).det ≠ 0 := by simp [diag,Matrix.det_fin_two,h0]
  have ht := trace_similar _ _ _ hs hd
  have hm (f : F[X] →+* E[X]) (A : Mat F) : (f.mapMatrix A).trace = f A.trace := by
    simp [Matrix.trace_fin_two,RingHom.mapMatrix_apply]
  rw [Matrix.trace_smul,smul_eq_mul,hm,hm,hw,map_pow,← mul_pow,ha',← map_pow] at ht
  exact Polynomial.map_injective j j.injective ht
end
end LUThick

namespace LUThick
open Polynomial LUJac LUSplice
variable {F : Type} [Field F] {x r s a c : F} {w : List F}
noncomputable section

def first (w : List F) := X*P X w 0 0 + P X w 0 1

def front (w : List F) (a : F) := X*first w - 2*C a*P X w 0 0

def J (w : List F) (a r : F) : Mat F :=
  !![first w,0;P X w 0 0, C (2*a*w.prod)*C r]

lemma first_ne (w : List F) : first w ≠ 0 := by
  by_cases hn : 0 < w.length
  · have hh := jac_head w hn
    have hl : (first w).coeff (w.length+1) = 1 := by
      rw [first,coeff_add,mul_comm X,coeff_mul_X,hh.2.1,coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (hh.1 0 1) (Nat.lt_succ_self _)),add_zero]
    intro h
    rw [h,coeff_zero] at hl
    exact zero_ne_one hl
  have he : w=[] := by simpa using hn
  simp [he,first,P]

lemma front_eq (h : w.Palindrome) (hw : Valid (a::(w++[a]))) :
    front w a = X^(w.length+2) := by
  have ht := common_trace h a 0 (2*a) (zero_add _) X
  rw [hw.2 X (by simp),List.length_cons,List.length_append,List.length_singleton] at ht
  unfold front first
  rw [← ht]
  simp [block,P,LUJac.M,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,map_ofNat]
  ring

lemma J_ne (h : 2*a ≠ 0) (hw : ∀ c ∈ w, c ≠ 0) (hr : r ≠ 0) :
    (J w a r).det ≠ 0 := by
  have hp := List.prod_ne_zero (fun hv => hw 0 hv rfl)
  rw [Matrix.det_fin_two]
  change first w * (C (2*a*w.prod)*C r) - 0*P X w 0 0 ≠ 0
  rw [zero_mul,sub_zero]
  exact mul_ne_zero (first_ne w) (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero h hp)) (C_ne_zero.mpr hr))

lemma block_eq (h : w.Palindrome) (a r s c : F)
    (hc : (2*a*w.prod)*(2*a)*r*(1-s)=c) :
    P X (block w (2*a*(1-s)) (2*a*s)) * J w a r = J w a s * M (front w a) c := by
  have he : C c = C (2*a*w.prod)*C (2*a)*C r*(1-C s) := by
    rw [← hc,map_mul,map_mul,map_mul,map_sub,map_one]
  have he' : C (2*a*w.prod)=2*C a*(P X w).det := by rw [jac_det,map_mul,map_mul,map_ofNat]
  simp only [J,block,P,front,first,LUJac.M]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,
      he,he',Matrix.det_fin_two,map_mul,map_sub,map_one,map_ofNat,mirror h X] <;> ring

def stretch (w : List F) (a x : F) := (2*a*w.prod)*(2*a)/x^2

lemma substitute {u : List F} (h : w.Palindrome) (ha : 2*a ≠ 0)
    (hw : ∀ c ∈ w, c ≠ 0) (hx : x ≠ 0)
    (hs : s ≠ 0) (hu : ∀ c ∈ u, c ≠ 0) (hr : Ratio x r u s) :
    ∃ v : List F, v.length = (w.length+2)*u.length ∧ (∀ c ∈ v, c ≠ 0) ∧
      P X v * J w a (r/x) =
        J w a (s/x) * P (front w a) (u.map (stretch w a x * ·)) := by
  induction u generalizing r with
  | nil =>
    change r=s at hr
    exact ⟨[],by simp,by simp,by simp [hr,P]⟩
  | cons c u ih =>
    obtain ⟨t,ht,hr⟩ := hr
    obtain ⟨hc,hu⟩ := List.forall_mem_cons.mp hu
    obtain ⟨v,hl,hv,he⟩ := ih hu hr
    have h0 : t ≠ 0 := by
      cases u with
      | nil =>
        change t=s at hr
        subst t
        exact by assumption
      | cons d l =>
        obtain ⟨b,hb,_⟩ := hr
        exact fun e => hu d (by simp) (by rw [← hb,e,zero_mul])
    have hx' : 1-t/x ≠ 0 := sub_ne_zero.mpr fun e => hc (by
      have := (eq_div_iff hx).mp e
      rw [← ht,← this,one_mul,sub_self,mul_zero])
    let b := block w (2*a*(1-t/x)) (2*a*(t/x))
    have hh : P X b * J w a (r/x) = J w a (t/x)*M (front w a) (stretch w a x*c) := by
      apply block_eq h
      rw [← ht,stretch]
      field_simp
    refine ⟨b++v,?_,?_,?_⟩
    · rw [List.length_append,hl,List.length_cons,Nat.mul_succ,add_comm]
      rfl
    · exact List.forall_mem_append.mpr ⟨List.forall_mem_cons.mpr ⟨mul_ne_zero ha hx',
        List.forall_mem_cons.mpr ⟨mul_ne_zero ha (div_ne_zero h0 hx),hw⟩⟩,hv⟩
    · rw [app,Matrix.mul_assoc,hh,← Matrix.mul_assoc,he,Matrix.mul_assoc,List.map_cons,P]
end
end LUThick

open Polynomial LUJac LUSplice LUThick in
theorem lu_ratio_substitution {F : Type} [Field F] (h2 : (2:F) ≠ 0)
    (m : ℕ) (hm : 2 ≤ m) (h : Symmetric F m) (u : List F) (x r : F)
    (hl : 0 < u.length) (hu : ∀ c ∈ u, c ≠ 0) (ht : (P X u).trace=X^u.length)
    (hx : x ≠ 0) (hr : Ratio x r u r) :
    ∃ v : List F, v.length=m*u.length ∧ Valid v := by
  obtain ⟨a,w,hw,hs,hv⟩ := unpack h hm
  have ha : 2*a ≠ 0 := mul_ne_zero h2 (hv.1 _ (by simp))
  have hw' : ∀ c ∈ w, c ≠ 0 := fun c hc => hv.1 c (by simp [hc])
  have hr' : r ≠ 0 := by
    cases u with
    | nil => simp at hl
    | cons b l =>
      obtain ⟨t,he,_⟩ := hr
      exact fun e => hu b (by simp) (by rw [← he,e,zero_mul])
  obtain ⟨v,hl',hz,he⟩ := substitute hs ha hw' hx hr' hu hr
  have htr := trace_similar _ _ _ he (J_ne ha hw' (div_ne_zero hr' hx))
  have hk : stretch w a x ≠ 0 := div_ne_zero (mul_ne_zero
    (mul_ne_zero ha (List.prod_ne_zero fun hb => hw' 0 hb rfl)) ha) (pow_ne_zero _ hx)
  rw [scale_trace ht _ hk,front_eq hs hv,← pow_mul,← hl'] at htr
  rw [hw] at hl'
  refine ⟨v,hl',hz,?_⟩
  intro t _
  let f := eval₂RingHom (C : F →+* F[X]) t
  have hp (l : List F) : f.mapMatrix (P X l) = P t l := by
    induction l with
    | nil => simp [P]
    | cons c l ih =>
      rw [P,P,map_mul,ih]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [LUJac.M,RingHom.mapMatrix_apply,f]
  have hh := congrArg f htr
  rw [map_pow,show f X=t by simp [f]] at hh
  rw [← hp,← hh]
  simp [Matrix.trace_fin_two,RingHom.mapMatrix_apply]
