import AFTD.Prelude
import AFTD.Kb.Tcs.LuRatioSubstitution
import AFTD.Kb.Tcs.LuPeriodicRatio
import AFTD.Kb.Tcs.LuSpliceValid
import AFTD.Kb.Tcs.LuReflectedMultiplier
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_fold_complement_iff

Topic: graphs   Node: 6a66884ad202

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Complementary product criterion for lu_reflected_multiplier. Experiment 65123, tool lu_fold_complements.

Let a palindrome u of odd length n have nonzero weights, pure Jacobi trace and determinant 1/4. It gives the Fold at 1/2 used to multiply lengths precisely when there is another such palindrome of the same length whose lower left transfer entry is complementary to that of u. The two entries must multiply to (X^(2n)−1)/(X²−1).
-/

set_option maxHeartbeats 5400000
set_option maxRecDepth 6000
namespace LUComp
open LUJac LUSplice LUThick LUFold Matrix Polynomial
variable {F : Type} [Field F] {a b r s : F} {u v : List F}
noncomputable section

def twist (r : F) : LUThick.Mat F :=
  !![X, -C r; C ((1-r)⁻¹), -C (r/(1-r))*X]

lemma pass (hr : 1-r ≠ 0) (hs : 1-s ≠ 0) :
    LUJac.M X ((1-r)*s) * twist r =
      twist s * LUJac.M X (r*(1-s)) := by
  have ha : (1-r)*s*(1-r)⁻¹=s := by field_simp
  have hb : (1-r)*s*(r/(1-r))=s*r := by field_simp
  have hc : (1-s)⁻¹-s/(1-s)=1 := by field_simp
  have hd : (1-s)⁻¹*(r*(1-s))=r := by field_simp
  apply Matrix.ext;intro i j
  fin_cases i <;> fin_cases j <;>
    simp [LUJac.M,twist,Matrix.mul_apply,Fin.sum_univ_two]
  · have h : C (1-r)*C s*C ((1-r)⁻¹)=C s := by rw [←map_mul,←map_mul,ha]
    simp only [map_sub,map_one] at h
    linear_combination h
  · have h : C ((1-r)*s)*C (r/(1-r))=C s*C r := by rw [←map_mul,hb,map_mul]
    simp only [map_mul,map_sub,map_one] at h
    linear_combination X*h
  · have h : C ((1-s)⁻¹)-C (s/(1-s))=1 := by rw [←map_sub,hc,map_one]
    linear_combination -X*h
  · have h : C ((1-s)⁻¹)*C (r*(1-s))=C r := by rw [←map_mul,hd]
    simp only [map_mul,map_sub,map_one] at h
    linear_combination -h

lemma around (a : F) (u : List F) :
    P X (a::(u++[a])) = LUJac.M X a * P X u * LUJac.M X a := by
  rw [P,app,P,P,one_mul]

lemma both (hr : r≠0) (hr' : 1-r≠0) (hs : s≠0) (hs' : 1-s≠0) :
    P X ((1-r)*s::(v++[(1-r)*s])) * twist r =
        twist (1-r) * P X (r*(1-s)::(u++[r*(1-s)])) ↔
    P X v * twist s = twist (1-s) * P X u := by
  have t := pass (r:=1-s) (s:=1-r) (by rwa [sub_sub_cancel]) (by rwa [sub_sub_cancel])
  rw [sub_sub_cancel,sub_sub_cancel,mul_comm s,mul_comm (1-s)] at t
  rw [around,around,Matrix.mul_assoc,pass hr' hs',←Matrix.mul_assoc,
    ← Matrix.mul_assoc,←Matrix.mul_assoc (twist (1-r)),←t]
  simp only [Matrix.mul_assoc]
  let f := LUJac.M X ((1-r)*s)
  let g := LUJac.M X (r*(1-s))
  constructor
  · intro e
    have e' := congrArg (fun A : LUThick.Mat F => f.adjugate * A * g.adjugate) e
    change f.adjugate*(f*(P X v*(twist s*g)))*g.adjugate =
      f.adjugate*(f*(twist (1-s)*(P X u*g)))*g.adjugate at e'
    have left : f.det≠0 := by simp [f,LUJac.M,Matrix.det_fin_two,hs];simpa using (C_ne_zero.mpr hr')
    have right : g.det≠0 := by simp [g,LUJac.M,Matrix.det_fin_two,hr];simpa using (C_ne_zero.mpr hs')
    simp only [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul] at e'
    simp only [Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one] at e'
    exact smul_right_injective _ right (smul_right_injective _ left e')
  · intro h
    rw [←Matrix.mul_assoc (P X v),h,Matrix.mul_assoc]

def Pair (r : F) (u v : List F) : Prop :=
  P X v * twist r = twist (1-r) * P X u

lemma dual (hu : Fold r u) (nz : ∀ a ∈ u, a ≠ 0) (hr : 1-r≠0) :
    ∃ v : List F, v.length=u.length ∧ v.Palindrome ∧ (∀ b ∈ v, b≠0) ∧ Pair r u v := by
  induction hu with
  | single r =>
    have nr : r ≠ 0 := left_ne_zero_of_mul (nz (r*r) (by simp))
    refine ⟨[(1-r)*(1-r)],rfl,.singleton _,by simp [hr],?_⟩
    have e := pass hr (s:=1-r) (by rwa [sub_sub_cancel])
    rw [sub_sub_cancel] at e
    simpa [Pair,P] using e
  | @wrap r s u h ih =>
    have nz' : ∀ a ∈ u, a ≠ 0 := fun a ha => nz a (by simp [ha])
    have nr := left_ne_zero_of_mul (nz _ (List.mem_cons_self ..))
    have ns := right_ne_zero_of_mul (nz _ (List.mem_cons_self ..))
    obtain ⟨v,len,hv,nv,e⟩ := ih nz' ns
    have n := (h.info nz').1
    exact ⟨(1-r)*s::(v++[(1-r)*s]),by simp [len],.cons_concat _ hv,
      by simp only [List.forall_mem_cons,List.forall_mem_append];exact ⟨mul_ne_zero hr n,nv,mul_ne_zero hr n,by simp⟩,(both nr hr n ns).mpr e⟩

lemma leading (a : F) (w : List F) :
    let A := P X (a::(w++[a]))
    (A 1 0).coeff (w.length+1)=1 ∧ (A 0 1).coeff (w.length+1)= -a ∧
    (X*A 1 1).coeff (w.length+1)= -a := by
  have info (v : List F) : (P X v 0 0).coeff v.length=1 := by
    by_cases hv : 0< v.length
    · exact (jac_head _ hv).2.1
    have h : v=[] := by simpa using hv
    simp [h,P]
  have k (v : List F) : P X (a::v) 0 1= -C a*P X v 0 0 := by
    rw [P];simp [LUJac.M,Matrix.mul_apply,Fin.sum_univ_two];ring
  have h : a::(w++[a])=(a::w)++[a] := rfl
  refine ⟨?_,?_,?_⟩
  · rw [h,app,P,P,one_mul]
    simpa [LUJac.M,Matrix.mul_apply,Fin.sum_univ_two] using info (a::w)
  · rw [k,neg_mul,coeff_neg,coeff_C_mul]
    simpa using congrArg (fun i => -(a*i)) (info (w++[a]))
  · rw [h,app,P,P,one_mul,coeff_X_mul]
    simp [LUJac.M,Matrix.mul_apply,Fin.sum_univ_two,k,neg_mul,coeff_neg,coeff_C_mul,info]

lemma next (hr : r≠0) (hr' : 1-r≠0) (e : Pair r (a::(u++[a])) (b::(v++[b])))
    (l : v.length=u.length) : b=(1-r)*(1-a/r) := by
  let U := P X (a::(u++[a]))
  let V := P X (b::(v++[b]))
  have h : -C r*V 1 0-C (r/(1-r))*(X*V 1 1) =
      C (r⁻¹)*U 0 1-C ((1-r)/r)*(X*U 1 1) := by
    unfold Pair at e
    have f := congrFun (congrFun e 1) 1
    simp [twist,Matrix.mul_apply,Fin.sum_univ_two] at f
    unfold U V
    linear_combination f
  have g := congrArg (fun p : F[X] => p.coeff (u.length+1)) h
  obtain ⟨h₁,h₂,h₃⟩ := leading a u
  obtain ⟨g₁,g₂,g₃⟩ := leading b v
  rw [l] at g₁ g₃
  dsimp only [U,V] at g
  simp only [coeff_sub,neg_mul,coeff_neg,coeff_C_mul,h₂,h₃,g₁,g₃] at g
  field_simp at g ⊢
  apply mul_left_cancel₀ hr
  linear_combination g

lemma unfoldPair (hu : u.Palindrome) (hv : v.Palindrome) (l : v.length=u.length)
    (odd : Odd u.length) (nu : ∀ a ∈ u,a≠0) (nv : ∀ b ∈ v,b≠0)
    (hr : r≠0) (hr' : 1-r≠0) (e : Pair r u v) : Fold r u := by
  induction hu generalizing r v with
  | nil => simp at odd
  | singleton a =>
    cases hv with
    | nil => simp at l
    | singleton b =>
      unfold Pair at e
      have h := congrFun (congrFun e 1) 1
      simp [P,LUJac.M,twist,Matrix.mul_apply,Fin.sum_univ_two] at h
      have eq : a=r*r := by
        have t := congrArg (Polynomial.eval (0:F)) h
        simp at t
        field_simp at t
        first | linear_combination t | linear_combination -t
      rw [eq];exact .single _
    | cons_concat b _ => simp at l
  | @cons_concat a u hu ih =>
    cases hv with
    | nil => simp at l
    | singleton b => simp at l
    | @cons_concat b v hv =>
      have l' : v.length=u.length := by simpa using l
      let s := 1-a/r
      have ha : a=r*(1-s) := by unfold s;field_simp;ring
      have hb : b=(1-r)*s := by
        exact next hr hr' e l'
      have hs : s≠0 := right_ne_zero_of_mul (hb ▸ nv _ (List.mem_cons_self ..) : (1-r)*s≠0)
      have ht : 1-s≠0 := right_ne_zero_of_mul (ha ▸ nu _ (List.mem_cons_self ..) : r*(1-s)≠0)
      rw [ha,hb] at e
      have o : Odd u.length := by simpa [Nat.odd_add_one,Nat.even_add_one] using odd
      have out := ih hv l' o (fun x h => nu x (by simp [h])) (fun x h => nv x (by simp [h]))
        hs ht ((both hr hr' hs ht).mp e)
      rw [ha]
      exact .wrap _ out

lemma matrixForm (h2 : (2:F)≠0) :
    C (2:F) • twist (1/2:F) = !![2*X,-1;4,-2*X] := by
  have h : (1:F)-1/2=1/2 := by field_simp;ring
  have t : (1/2:F)/(1/2)=1 := div_self (by simp [h2])
  have g : C (2:F)*C (1/2)=1 := by rw [←map_mul,show (2:F)*(1/2)=1 by field_simp,map_one]
  simp only [one_div] at h t
  apply Matrix.ext;intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply,smul_eq_mul,twist,h,t,map_ofNat] <;>
    first | ring1 | exact (by simpa [map_ofNat] using g)

lemma discriminant (A : LUThick.Mat F) (hA : A 0 0=X*A 1 0+A 1 1) :
    A.trace^2-4*A.det=A 1 0*(4*A 0 1+X^2*A 1 0) := by
  rw [Matrix.trace_fin_two,Matrix.det_fin_two,hA];ring

lemma convert (h2 : (2:F)≠0) (hu : u.Palindrome) (hv : v.Palindrome)
    (ht : (P X u).trace=X^u.length) (odd : Odd u.length)
    (hd : 4*(P X u).det=1) :
    Pair (1/2) u v ↔ (P X v).trace=X^u.length ∧ 4*(P X v).det=1 ∧
      (X^2-1)*P X u 1 0*P X v 1 0=(X^u.length)^2-1 := by
  let A := P X u
  let B := P X v
  let T : LUThick.Mat F := !![2*X,-1;4,-2*X]
  have ne : (2:F[X])≠0 := by simpa [map_ofNat] using (C_ne_zero.mpr h2)
  have equiv : Pair (1/2) u v ↔ B*T=T*A := by
    have h : (1:F)-1/2=1/2 := by field_simp;ring
    unfold Pair
    rw [h,show T = _ from (matrixForm h2).symm, Matrix.mul_smul,Matrix.smul_mul]
    exact (smul_right_injective _ (C_ne_zero.mpr h2)).eq_iff.symm
  have ma : A 0 0=X*A 1 0+A 1 1 := mirror hu X
  have mb : B 0 0=X*B 1 0+B 1 1 := mirror hv X
  have da := discriminant A ma
  have db := discriminant B mb
  change A.trace = _ at ht
  change 4*A.det = _ at hd
  rw [ht,hd] at da
  rw [equiv]
  change B*T=T*A ↔ B.trace=_ ∧ 4*B.det=_ ∧ (X^2-1)*A 1 0*B 1 0=_
  constructor
  · intro h
    have e := congrFun (congrFun h 1) 0
    have f := congrFun (congrFun h 1) 1
    have g := congrFun (congrFun h 0) 0
    simp [T,Matrix.mul_apply,Fin.sum_univ_two] at e f g
    have t : B.trace=X^u.length := by
      apply mul_left_cancel₀ ne
      rw [←ht,Matrix.trace_fin_two,Matrix.trace_fin_two]
      linear_combination e + 2*ma + 2*mb
    have tr := ht.trans t.symm
    rw [Matrix.trace_fin_two,Matrix.trace_fin_two] at tr
    have x : 4*A 0 1+X^2*A 1 0=(X^2-1)*B 1 0 := by
      linear_combination -f+X*tr-X*ma+X*mb
    have y : 4*B 0 1+X^2*B 1 0=(X^2-1)*A 1 0 := by
      linear_combination g+X*tr+X*ma-X*mb
    rw [x] at da
    rw [y,t] at db
    refine ⟨t,?_,?_⟩
    · linear_combination da-db
    linear_combination -da
  rintro ⟨t,d,w⟩
  have nz : (X^u.length:F[X])^2-1≠0 := by
    have l : u.length≠0 := by obtain ⟨i,e⟩ := odd;omega
    intro h
    have e := congrArg (Polynomial.eval (0:F)) h
    simp [zero_pow l] at e
  have nn := w.symm ▸ nz
  have x : 4*A 0 1+X^2*A 1 0=(X^2-1)*B 1 0 := by
    apply mul_left_cancel₀ (right_ne_zero_of_mul (left_ne_zero_of_mul nn))
    rw [←da,←w];ring
  have y : 4*B 0 1+X^2*B 1 0=(X^2-1)*A 1 0 := by
    apply mul_left_cancel₀ (right_ne_zero_of_mul nn)
    rw [←db,t,d,←w];ring
  have tr := ht.trans t.symm
  rw [Matrix.trace_fin_two,Matrix.trace_fin_two] at tr
  apply Matrix.ext;intro i j
  fin_cases i <;> fin_cases j <;> simp [T,Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination y-X*tr-X*ma+X*mb
  · apply mul_left_cancel₀ ne
    linear_combination -X*x-X*y+tr-ma-mb
  · linear_combination -2*tr-2*ma-2*mb
  · linear_combination -x+X*tr-X*ma+X*mb
end
end LUComp

open LUJac LUFold Polynomial in
theorem lu_fold_complement_iff {F : Type} [Field F] (h2 : (2:F)≠0) {u : List F}
    (hu : u.Palindrome) (odd : Odd u.length) (nz : ∀ a ∈ u,a≠0)
    (ht : (P X u).trace=X^u.length) (hd : 4*(P X u).det=1) :
    Fold (1/2:F) u ↔
      ∃ v : List F, v.length=u.length ∧ v.Palindrome ∧ (∀ b ∈ v,b≠0) ∧
        (P X v).trace=X^u.length ∧ 4*(P X v).det=1 ∧
        (X^2-1)*P X u 1 0*P X v 1 0=(X^u.length)^2-1 := by
  have t : (1:F)-1/2=1/2 := by field_simp;ring
  have h : (1/2:F)≠0 := by simp [h2]
  have g : (1:F)-1/2≠0 := t.symm ▸ h
  constructor
  · intro e
    obtain ⟨v,l,hv,nv,f⟩ := LUComp.dual e nz g
    exact ⟨v,l,hv,nv,(LUComp.convert h2 hu hv ht odd hd).mp f⟩
  rintro ⟨v,l,hv,nv,e⟩
  exact LUComp.unfoldPair hu hv l odd nz nv h g ((LUComp.convert h2 hu hv ht odd hd).mpr e)
