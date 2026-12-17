import AFTD.Prelude
import AFTD.Kb.Tcs.LuCyclicPhaseSetup
import AFTD.Kb.Tcs.M
import AFTD.Kb.GameTheoryEconomics.MinimaxLoomisMuAux
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_cyclic_phase_rows

Topic: graphs   Node: d96a68f22c28

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Fourier cancellation for the coefficients of the trace of a cyclic transfer. Experiment 65011.

For a multiplicative phase on constant-one polynomials modulo X^(d+1), nontrivial at slot d≥2, fix a suffix of length at least d−1 and d−2 intervening nonzero weights. Replacing the first weight a by zero and rotating it to the end changes the phase by a factor H(a,b) depending on the d-th weight b and the fixed data, independent of all further intervening weights. The factor has modulus one, and distinct rows are orthogonal over the full field.
-/

set_option maxHeartbeats 4800000
set_option maxRecDepth 6500
namespace LUPhase
open Polynomial Matrix Finset
noncomputable section
variable {F : Type} [Field F] {d : ℕ} {χ : F[X] → ℂ} {B P Z : Mat F} {a b : F}

def ok (d : ℕ) (P : Mat F) : Prop :=
  eval 0 (P 0 0)=1 ∧ eval 0 (P 0 1)=0 ∧ eval 0 (P 1 0)=0 ∧ X^(d-1) ∣ P.det

lemma is_ok {w : List F} (len : d-1 ≤ w.length) : ok d (block w) := by
  refine ⟨(base w).1,(base w).2.1,(base w).2.2.1,?_⟩
  rw [determinant]
  exact dvd_mul_of_dvd_left (pow_dvd_pow X len) _

lemma underX {g : F[X]} (h : eval 0 g=0) : X ∣ g := by
  rwa [X_dvd_iff,coeff_zero_eq_eval_zero]

def mixed (P B : Mat F) (a : F) : F[X] := by
  exact P 0 0 * B 0 0+X*C a*(P 0 0+P 1 0)*(B 0 0-B 0 1)

lemma mixed_unit (pb : ok d P) (bb : ok d B) (a : F) : unit (mixed P B a) := by
  simp [mixed,unit,pb.1,bb.1]

lemma cross (P B Z : Mat F) (a : F) :
    let L := P*Z*B
    let s := (Z*B) 1 0
    let t := (P*Z) 0 1
    (edge a*L).trace * (L 0 0*P 0 0*B 0 0) - (L 0 0)^2 * mixed P B a =
    X*C a*(P.det*s*B 0 0*(L 0 0-L 0 1)
           - B.det*t*L 0 0*(P 0 0+P 1 0) - P 0 0*B 0 0*(P.det*Z.det*B.det)) := by
  intro L s t
  have u : P 0 0*L 1 0-P 1 0*L 0 0=P.det*s := by
    dsimp only [L,s]
    rw [mul_assoc]
    simp only [Matrix.mul_apply,Fin.sum_univ_two,det_fin_two]
    ring
  have v : B 0 0*L 0 1-B 0 1*L 0 0=B.det*t := by
    dsimp only [L,t]
    simp only [Matrix.mul_apply,Fin.sum_univ_two,det_fin_two]
    ring
  have e : L 0 0*L 1 1-L 0 1*L 1 0=P.det*Z.det*B.det := by
    rw [←det_fin_two]
    unfold L
    rw [det_mul,det_mul]
  simp only [mixed,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,e00,e01,e10,e11]
  linear_combination X*C a*B 0 0*(L 0 0-L 0 1)*u -
    X*C a*L 0 0*(P 0 0+P 1 0)*v - X*C a*P 0 0*B 0 0*e

lemma elim (hd : 2 ≤ d) (hc : primitive d χ) (pb : ok d P) (bb : ok d B)
    (z : List F) (a : F) :
    χ (edge a*(P*block z*B)).trace =
      χ (mixed P B a)/(χ (P 0 0)*χ (B 0 0))*χ ((P*block z*B) 0 0) := by
  let L := P*block z*B
  have sb : X ∣ (block z*B) 1 0 := underX (by
    simp [Matrix.mul_apply,Fin.sum_univ_two,(base z).2.2.1,bb.2.2.1])
  have tp : X ∣ (P*block z) 0 1 := underX (by
    simp [Matrix.mul_apply,Fin.sum_univ_two,pb.2.1,(base z).2.1])
  have aux {f g : F[X]} (e : X^(d-1) ∣ f) (v : X ∣ g) : X^d ∣ f*g := by
    have h := mul_dvd_mul e v
    rwa [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)] at h
  have dv : X^(d+1) ∣ (edge a*L).trace*(L 0 0*P 0 0*B 0 0) - (L 0 0)^2*mixed P B a := by
    dsimp only [L]
    rw [cross,pow_succ']
    rw [mul_assoc X]
    refine mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_right ?_ _)
    refine dvd_sub (dvd_sub ?_ ?_) ?_
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (aux pb.2.2.2 sb) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (aux bb.2.2.2 tp) _) _
    exact dvd_mul_of_dvd_right (aux (dvd_mul_of_dvd_left pb.2.2.2 _)
      (dvd_trans (dvd_pow_self X (by omega : d-1≠0)) bb.2.2.2)) _
  have l : unit (L 0 0) := by
    simp [unit,L,Matrix.mul_apply,Fin.sum_univ_two,pb.1,pb.2.1,bb.1,bb.2.2.1,(base z).1]
  have tr : unit (edge a*L).trace := by
    simp only [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,e00,e01,e10,e11]
    simp [unit,show eval 0 (L 0 0)=1 from l]
  have ph : unit (P 0 0) := pb.1
  have bh : unit (B 0 0) := bb.1
  have mixedh := mixed_unit pb bb a
  have mu {U V : F[X]} (p : unit U) (q : unit V) : unit (U*V) := by
    unfold unit at *;rw [eval_mul,p,q,mul_one]
  have nz {U : F[X]} (h : unit U) : χ U ≠ 0 := norm_ne_zero_iff.mp (by rw [hc.1 _ h];norm_num)
  rw [pow_two] at dv
  have t := hc.2.2.1 _ _ (mu tr (mu (mu l ph) bh)) (mu (mu l l) mixedh) dv
  rw [hc.2.1 _ _ tr (mu (mu l ph) bh),hc.2.1 _ _ (mu l ph) bh,hc.2.1 _ _ l ph,
    hc.2.1 _ _ (mu l l) mixedh,hc.2.1 _ _ l l] at t
  rw [div_mul_eq_mul_div,eq_div_iff (mul_ne_zero (nz ph) (nz bh))]
  apply mul_left_cancel₀ (nz l)
  unfold L at *
  linear_combination t

lemma cross2 (S B : Mat F) (a c b : F) :
    mixed (S*edge b) B a*mixed (S*edge 0) B c -
    mixed (S*edge b) B c*mixed (S*edge 0) B a =
    X^2*C (-(a-c)*b)*B 0 0*(B 0 0-B 0 1)*S.det := by
  simp only [mixed,Matrix.mul_apply,Fin.sum_univ_two,e00,e01,e10,e11,
    det_fin_two,map_zero,map_mul,map_neg,map_sub]
  ring

lemma nontrivial (hc : primitive d χ) {P : F[X]} (ph : unit P) : χ P≠0 :=
  norm_ne_zero_iff.mp (by rw [hc.1 _ ph];norm_num)

lemma prodUnit {P Q : F[X]} (u : unit P) (v : unit Q) : unit (P*Q) := by
  unfold unit at *;rw [eval_mul,u,v,mul_one]

lemma topShift (hd : 1 ≤ d) (hc : primitive d χ)
    {P Q : F[X]} (u : unit P) (v : unit Q)
    (t : F[X]) (e : P-Q=X^d*t) :
    χ P=χ Q*χ (1+X^d*C (eval 0 t)) := by
  have vu : unit (1+X^d*C (eval 0 t)) := by simp [unit,zero_pow (by omega : d≠0)]
  rw [←hc.2.1 _ _ v vu]
  apply hc.2.2.1 _ _ u (prodUnit v vu)
  rw [pow_succ,show P-Q*(1+X^d*C (eval 0 t))=X^d*(t-Q*C (eval 0 t)) by linear_combination e]
  exact mul_dvd_mul dvd_rfl (underX (by simp [show eval 0 Q=1 from v]))

lemma charSum [Fintype F] (hd : 1 ≤ d) (hc : primitive d χ) (ha : a≠0) :
    (∑ b : F, χ (1+X^d*C (a*b)))=0 := by
  classical
  obtain ⟨c,ne⟩ := hc.2.2.2
  let v := c/a
  have va : a*v=c := by unfold v;field_simp
  let f := fun b : F => χ (1+X^d*C (a*b))
  have u (z : F) : unit (1+X^d*C z) := by simp [unit,zero_pow (by omega : d≠0)]
  have step (b : F) : f (b+v) = f b * χ (1+X^d*C c) := by
    dsimp only [f]
    rw [mul_add,va,←hc.2.1 _ _ (u _) (u _)]
    apply hc.2.2.1 _ _ (u _) (prodUnit (u _) (u _))
    rw [map_add,show 1+X^d*(C (a*b)+C c)-(1+X^d*C (a*b))*(1+X^d*C c)=
        X^(d+d)*(-C (a*b)*C c) by rw [pow_add];ring]
    exact dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _
  have s : (∑ b, f b)*(χ (1+X^d*C c)-1)=0 := by
    rw [mul_sub,mul_one,Finset.sum_mul]
    simp_rw [←step]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight v) f)
  exact (mul_eq_zero.mp s).resolve_right (sub_ne_zero.mpr ne)

lemma compare {S : List F} (hd : 2 ≤ d) (hc : primitive d χ)
    (bb : ok d B) (hm : S.length=d-2) (a c b : F) :
    χ (mixed (block S*edge b) B a)*χ (mixed (block S*edge 0) B c)=
    χ (mixed (block S*edge b) B c)*χ (mixed (block S*edge 0) B a)*
      χ (1+X^d*C ((-(a-c)*(S.map fun x => -x).prod)*b)) := by
  have pb (u : F) : ok d (block S*edge u) := by
    have h := is_ok (F:=F) (d:=d) (w:=S++[u]) (by simp;omega)
    rwa [join,block,block,mul_one] at h
  have h1 := mixed_unit (pb b) bb a
  have h2 := mixed_unit (pb 0) bb c
  have h3 := mixed_unit (pb b) bb c
  have h4 := mixed_unit (pb 0) bb a
  rw [←hc.2.1 _ _ h1 h2,←hc.2.1 _ _ h3 h4]
  let t := (S.map fun x => -x).prod
  let M := C (-(a-c)*b)*B 0 0*(B 0 0-B 0 1)*C t
  have val : eval 0 M=(-(a-c)*t)*b := by
    simp [M,bb.1,bb.2.1];ring
  rw [←show eval 0 M=(-(a-c)*(S.map fun x => -x).prod)*b from val]
  apply topShift (by omega) hc (prodUnit h1 h2) (prodUnit h3 h4)
  rw [cross2,determinant,hm]
  have e : (X:F[X])^2*X^(d-2)=X^d := by rw [←pow_add,show 2+(d-2)=d by omega]
  unfold M t
  linear_combination C (-(a-c)*b)*B 0 0*(B 0 0-B 0 1)*C (S.map fun x => -x).prod*e

lemma starInv {v : ℂ} (e : ‖v‖=1) : star v = v⁻¹ := by
  have h : v*star v=1 := by
    change v*(starRingEnd ℂ v)=1
    rw [Complex.mul_conj',e,Complex.ofReal_one,one_pow]
  exact eq_inv_of_mul_eq_one_right h

end
end LUPhase

open LUPhase Finset Polynomial in
theorem lu_cyclic_phase_rows {F : Type} [Field F] [Fintype F]
    {d : ℕ} {χ : F[X] → ℂ} (hd : 2 ≤ d) (hc : primitive d χ)
    (fixed : List F) (hf : d-1 ≤ fixed.length) (mid : List F)
    (hm : mid.length=d-2) (nz : ∀ x ∈ mid, x ≠ 0) :
    ∃ H : F → F → ℂ, (∀ a b, ‖H a b‖=1) ∧
      (∀ a c : F, a≠c → ∑ b : F, H a b * star (H c b)=0) ∧
      ∀ (a b : F) (tail : List F),
        χ (cycle ((a::(mid++b::tail))++fixed)) =
        H a b * χ (cycle ((mid++b::tail)++(fixed++[0]))) := by
  classical
  let B := block fixed
  let P := fun b : F => block mid*edge b
  have bb : ok d B := is_ok hf
  have pb (u : F) : ok d (P u) := by
    have h := is_ok (F:=F) (d:=d) (w:=mid++[u]) (by simp;omega)
    rwa [join,block,block,mul_one] at h
  let H := fun a b : F => χ (mixed (P b) B a)/(χ (P b 0 0)*χ (B 0 0))
  have norm (a b : F) : ‖H a b‖=1 := by
    unfold H
    rw [norm_div,norm_mul,hc.1 _ (mixed_unit (pb b) bb a),
      hc.1 _ (show unit _ from (pb b).1),hc.1 _ (show unit _ from bb.1)]
    norm_num
  refine ⟨H,norm,?_,?_⟩
  · intro a c ne
    let t := -(a-c)*(mid.map fun x => -x).prod
    have tn : t≠0 := by
      apply mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr ne))
      apply List.prod_ne_zero
      simp
      exact fun v => nz 0 v rfl
    have comp (b : F) : H a b*star (H c b)=
        H a 0*star (H c 0)*χ (1+X^d*C (t*b)) := by
      rw [starInv (norm c b),starInv (norm c 0)]
      have den (b : F) : χ (P b 0 0)*χ (B 0 0)≠0 :=
        mul_ne_zero (nontrivial hc (show unit _ from (pb b).1)) (nontrivial hc (show unit _ from bb.1))
      have hc' (b : F) : χ (mixed (P b) B c)≠0 := nontrivial hc (mixed_unit (pb b) bb c)
      unfold H
      have e := compare hd hc bb hm a c b
      change χ (mixed (P b) B a)*χ (mixed (P 0) B c) =
        χ (mixed (P b) B c)*χ (mixed (P 0) B a)*χ (1+X^d*C (t*b)) at e
      have cancel (u : F) : χ (mixed (P u) B a)/(χ (P u 0 0)*χ (B 0 0)) *
          (χ (mixed (P u) B c)/(χ (P u 0 0)*χ (B 0 0)))⁻¹ =
          χ (mixed (P u) B a)/χ (mixed (P u) B c) := by
        rw [←div_eq_mul_inv,div_div_div_cancel_right₀ (den u)]
      rw [cancel,cancel,div_mul_eq_mul_div,div_eq_div_iff (hc' b) (hc' 0)]
      linear_combination e
    rw [sum_congr rfl (fun b _ => comp b)]
    rw [←Finset.mul_sum,charSum (by omega) hc tn,mul_zero]
  intro a b tail
  have e := elim hd hc (pb b) bb tail a
  rw [cycle,cycle,List.cons_append,block,List.append_assoc mid,List.cons_append,
    join,block,join,List.append_assoc mid,List.cons_append,join,block,join,join,block,block,mul_one]
  have eq (D : Mat F) : (D*edge 0).trace=D 0 0 := by
    simp only [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,e00,e01,e10,e11]
    simp
  simp only [←mul_assoc]
  rw [eq]
  unfold H P B at *
  simpa only [mul_assoc] using e
