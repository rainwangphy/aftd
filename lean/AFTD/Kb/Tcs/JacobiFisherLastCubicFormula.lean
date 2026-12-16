import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.JacobiFisherFirstIterateIffCubic
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# jacobi_fisher_last_cubic_formula

Topic: combinatorics   Node: 8d1dada52b7b

Provenance: original. Related work: OP-3727, the proposed two-parameter generalization of the angular tests motivated by arXiv:2612.17520, Section 4. Subtract the next two leading coefficients using orthogonality. Propagate the third normalized beta moment along with the preceding two. Test the proposed cubic in the homogeneous basis with the same moments and prove uniqueness by differentiating under the raised weight.

For a,b>0 and p=2m+e≥4 let R=2m(m+a+e−1)/[(p+a+b−1)p(p−1)], H=3(m−1)(m+a+e−2)/[(p+a+b−2)(p−2)]. The iterate at k=p−3 is a positive multiple of the homogeneous cubic in x and y=1−x whose coefficients of x³,x²y,xy²,y³ are respectively (1+3bR−bRH)/(a(a+1)(a+2)), 3(bRH−2bR)/(a(a+1)b), 3(bR−bRH)/(ab(b+1)) and bRH/(b(b+1)(b+2)). At order p=2m+e, e=0 or 1, the initial polynomial is x^e times the square of P_m^(b,a−1+e)(2x−1). At step k, q=p−k, apply x(1−x) times the second derivative, plus [a−(a+b)x] times the first derivative, plus q(q+a+b−1) times the polynomial.
-/

open Polynomial Finset
set_option maxHeartbeats 3800000
set_option maxRecDepth 3200
namespace JF
noncomputable section
variable {a b : ℝ} {W : Func}

theorem third_top (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (m : ℕ) (pm : 2 ≤ m) (f : ℝ[X]) (deg : f.natDegree ≤ m)
    (eig : L a (b+1) f= -C ((m:ℝ)*(m+a+b))*f) :
    let d := 2*(m:ℝ)+a+b
    let r := (m:ℝ)*(m+a-1)/(d-1)
    let t := ((m:ℝ)-1)*(m+a-2)/(d-2)
    let g := X*derivative f-C (m:ℝ)*f
    ∀ j : ℕ, m ≤ j →
      (X*(X*g-C r*f)-C (r*(r-t))*f).coeff j = 0 := by
  intro d r t g
  have h (i : ℕ) := JacobiFirstIterate.coeff_rec f a (a+(b+1))
    ((m:ℝ)*(m+a+b)) (by change L a (b+1) f+C _*f=0;rw [eig,neg_mul,neg_add_cancel]) i
  have hs : (2:ℝ) ≤ m := by exact_mod_cast pm
  have l : 0 < d-1 := by unfold d;linarith
  have u : 0 < d-2 := by unfold d;linarith
  have s : f.coeff (m-1) = -r*f.coeff m := by
    have e := h (m-1)
    rw [show m-1+1=m by omega,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at e
    unfold r
    rw [←neg_div,div_mul_eq_mul_div,eq_div_iff l.ne']
    unfold d
    linarith only [e]
  have s' : 2*f.coeff (m-2) = -t*f.coeff (m-1) := by
    have e := h (m-2)
    rw [show m-2+1=m-1 by omega,Nat.cast_sub pm,Nat.cast_ofNat] at e
    unfold t
    rw [←neg_div,div_mul_eq_mul_div,eq_div_iff u.ne']
    unfold d
    linarith only [e]
  intro j hj
  obtain ⟨i,rfl⟩ : ∃ i, j=i+1+1 := ⟨j-2,by omega⟩
  unfold g
  rw [coeff_sub,coeff_X_mul,coeff_sub,coeff_X_mul,coeff_sub,euler_coeff,coeff_C_mul,
    coeff_C_mul,coeff_C_mul]
  rcases (show i=m-2 ∨ i=m-1 ∨ m ≤ i by omega) with e|e|e
  · rw [e,show m-2+1=m-1 by omega,show m-1+1=m by omega,Nat.cast_sub pm,Nat.cast_ofNat]
    linear_combination -s'-(r-t)*s
  · rw [e,show m-1+1=m by omega,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one,
        coeff_eq_zero_of_natDegree_lt (show f.natDegree < m+1 by omega)]
    linear_combination -s
  rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree < i+1 by omega),
      coeff_eq_zero_of_natDegree_lt (show f.natDegree < i+1+1 by omega)]
  rcases eq_or_lt_of_le e with s|s
  · rw [s];ring
  rw [coeff_eq_zero_of_natDegree_lt (deg.trans_lt s)]
  ring

theorem raw_third (h : good W a b) (ha : 0<a) (hb : 0<b)
    (m : ℕ) (pm : 2 ≤ m) (f : ℝ[X]) (deg : f.natDegree ≤ m)
    (eig : L a (b+1) f= -C ((m:ℝ)*(m+a+b))*f) :
    let z := W (f^2)
    let u := W (X*f^2)
    let v := W (X*(X*f^2))
    let w := W (X*(X*(X*f^2)))
    let d := 2*(m:ℝ)+a+b
    let r := (m:ℝ)*(m+a-1)/(d-1)
    let t := ((m:ℝ)-1)*(m+a-2)/(d-2)
    (d+2)*w=(2*m+a+2)*v+2*r*(u-v)+2*r*(r-t)*(z-u) := by
  intro z u v w d r t
  let g := X*derivative f-C (m:ℝ)*f
  let k := X*(X*g-C r*f)-C (r*(r-t))*f
  have eig' : L a (b+1) f= -C ((m:ℝ)*(m+a+(b+1)-1))*f := by
    rw [show (m:ℝ)+a+(b+1)-1=m+a+b by ring,eig]
  have o := orth h.y ha (by positivity) m f eig' k (third_top a b ha hb m pm f deg eig)
  have bias := h.x.x.bias (f^2) (2*m)
  rw [show (1-X)*(X*derivative (f^2)-C (2*(m:ℝ))*f^2) =
    C 2*((1-X)*(f*g)) by unfold g;simp [derivative_pow];ring] at bias
  simp only [tilt_app,mul_left_comm X (C (2:ℝ)),cmul] at bias
  rw [tilt_app,show (1-X)*(f*k) =
      X*(X*((1-X)*(f*g)))-C r*(X*f^2-X*(X*f^2))-C (r*(r-t))*(f^2-X*f^2) by unfold k;ring,
      map_sub,map_sub,cmul,cmul,map_sub,map_sub] at o
  unfold d w v u z
  linarith only [o,bias]

theorem close_third (D B r t z u v w : ℝ)
    (str : (D+B-1)*r-(D+B-2)*t=D-2)
    (one : (D+B)*u=D*z)
    (two : (D+B)*(D+B+1)*v=(D*(D+1)+2*B*r)*z)
    (three : (D+B+2)*w=(D+2)*v+2*r*(u-v)+2*r*(r-t)*(z-u)) :
    (D+B)*(D+B+1)*(D+B+2)*w=(D*(D+1)*(D+2)+6*B*r*D-6*B*r*t)*z := by
  linear_combination (D+B)*(D+B+1)*three+(D+2-2*r)*two+
    (D+B+1)*2*r*(1-r+t)*one+2*B*r*z*str

end
end JF
namespace JF
noncomputable section
variable {a b : ℝ} {W : Func}

def rone (a b : ℝ) (p : ℕ) :=
  let m := ((p/2:ℕ):ℝ)
  let e := ((p%2:ℕ):ℝ)
  (2*m*(m+a+e-1))/(((p:ℝ)+a+b-1)*p*(p-1))
def rtwo (a b : ℝ) (p : ℕ) :=
  let m := ((p/2:ℕ):ℝ)
  let e := ((p%2:ℕ):ℝ)
  (3*(m-1)*(m+a+e-2))/(((p:ℝ)+a+b-2)*(p-2))

theorem init_third (a b : ℝ) (ha : 0<a) (hb : 0<b) (h : good W a b) (pw : 0<W 1)
    (p : ℕ) (hp : 4 ≤ p) :
    let f := jacobi_fisher_iterate a b p 0
    let q := (p:ℝ)
    (q+a+b)*(q+a+b+1)*(q+a+b+2)*W (X*(X*(X*f)))=
      ((q+a)*(q+a+1)*(q+a+2)+b*rone a b p*q*(q-1)*(3*(q+a)-(q-2)*rtwo a b p))*W f := by
  intro f q
  have qp : 4 ≤ q := by unfold q;exact_mod_cast hp
  let m := ((p/2:ℕ):ℝ)
  let e := ((p%2:ℕ):ℝ)
  let P := shifted_jacobi_polynomial (p/2) b (a-1+e)
  have eq : f=X^(p%2)*P^2 := rfl
  have eig : L (a+e) (b+1) P= -C (m*(m+(a+e)+b))*P := by
    have j := JacobiFirstIterate.jacobi_ode (p/2) b (a-1+e)
    rw [show a-1+e+1=a+e by ring,show (↑(p/2:ℕ):ℝ)+(a+e)+(b+1)-1=m+(a+e)+b by unfold m;ring] at j
    exact (eq_neg_of_add_eq_zero_left j).trans (neg_mul _ _).symm
  have wt : good (tilt W (X^(p%2))) (a+e) b := by
    rcases (show p%2=0 ∨ p%2=1 by omega) with u|u
    · simpa only [e,u,Nat.cast_zero,add_zero,pow_zero,good,tilt_app,one_mul] using h
    simp only [e,u,pow_one,Nat.cast_one]
    exact h.x
  have ep : 0 ≤ e := by unfold e;positivity
  have em : 2*m+e=q := by unfold m e q;exact_mod_cast (show 2*(p/2)+p%2=p by omega)
  let r := m*(m+(a+e)-1)/(q+a+b-1)
  let t := (m-1)*(m+(a+e)-2)/(q+a+b-2)
  have hl : 0<q+a+b-1 := by linarith
  have ht : 0<q+a+b-2 := by linarith
  have hq : 0<q-2 := by linarith
  have hq' : 0<q-1 := by linarith
  have rel : (q+a+b-1)*r-(q+a+b-2)*t=q+a-2 := by
    unfold r t
    rw [mul_div_cancel₀ _ hl.ne',mul_div_cancel₀ _ ht.ne']
    linarith only [em]
  have er : rone a b p*q*(q-1)=2*r := by
    change (2*m*(m+a+e-1))/((q+a+b-1)*q*(q-1))*q*(q-1)=_
    unfold r
    field_simp
    <;> ring
  have et : (q-2)*rtwo a b p=3*t := by
    change (q-2)*((3*(m-1)*(m+a+e-2))/((q+a+b-2)*(q-2)))=_
    unfold t
    field_simp
    <;> ring
  have third := raw_third wt (by positivity) hb (p/2) (by omega) P (upper _ _ _) eig
  rw [show 2*m+(a+e)=q+a by linarith] at third
  simp only [tilt_app,←eq,
    show (X:ℝ[X])^(p%2)*(X*P^2)=X*f by rw [eq];ring,
    show (X:ℝ[X])^(p%2)*(X*(X*P^2))=X*(X*f) by rw [eq];ring,
    show (X:ℝ[X])^(p%2)*(X*(X*(X*P^2)))=X*(X*(X*f)) by rw [eq];ring] at third
  obtain ⟨_,_,one,two⟩ := initial _ _ ha hb h pw p (by omega)
  change (q+a+b)*(q+a+b+1)*W (X*(X*f))=((q+a)*(q+a+1)+b*rone a b p*q*(q-1))*W f at two
  rw [mul_assoc b (rone _ _ _),mul_assoc b (rone _ _ _*q),er,mul_left_comm b 2,←mul_assoc 2 b r] at two
  rw [mul_assoc b (rone _ _ _),mul_assoc b (rone _ _ _*q),er,et,
    show b*(2*r)*(3*(q+a)-3*t)=6*b*r*(q+a)-6*b*r*t by ring,←add_sub_assoc]
  exact close_third (q+a) b r t (W f) (W (X*f)) (W (X*(X*f))) _ rel one two third

theorem third_step (h : good W a b) (q : ℝ) (f : ℝ[X]) :
    let g := L a b f+C (q*(q+a+b-1))*f
    W (X*(X*(X*g)))=3*(a+2)*W (X*(X*f))+(q-3)*(q+a+b+2)*W (X*(X*(X*f))) := by
  intro g
  have e : W (X*(X*(X*L a b f)))=3*(a+2)*W (X*(X*f))-3*(a+b+2)*W (X*(X*(X*f))) := by
    rw [←mul_assoc X X (L _ _ _),←mul_assoc,show (X:ℝ[X])*(X*X)=X^3 by ring,
      mul_comm _ (L _ _ _),h.adj,
      show f*L a b (X^3)=C (3*(a+2))*(X*(X*f))-C (3*(a+b+2))*(X*(X*(X*f))) by
        rw [show (3:ℕ)=2+1 by decide,power_lower]
        push_cast
        simp [mul_assoc, show (C (2:ℝ) : ℝ[X])=2 by rw [show (2:ℝ)=1+1 by norm_num,map_add,map_one];norm_num,
          show (C (3:ℝ) : ℝ[X])=3 by rw [show (3:ℝ)=1+1+1 by norm_num,map_add,map_add,map_one];norm_num]
        ring,map_sub,cmul,cmul]
  unfold g
  simp only [mul_add,mul_left_comm X (C _),map_add,e,cmul]
  ring

theorem third (a b : ℝ) (ha : 0<a) (hb : 0<b) (h : good W a b) (pw : 0<W 1)
    (p : ℕ) (hp : 4 ≤ p) (k : ℕ) (hk : k ≤ p) :
    let f := jacobi_fisher_iterate a b p k
    let q := (p:ℝ)-k
    (q+a+b)*(q+a+b+1)*(q+a+b+2)*W (X*(X*(X*f)))=
      ((q+a)*(q+a+1)*(q+a+2)+b*rone a b p*q*(q-1)*(3*(q+a)-(q-2)*rtwo a b p))*W f := by
  induction k with
  | zero => simpa using init_third _ _ ha hb h pw p hp
  | succ k ih =>
    have kk : k≤p := by omega
    let q := (p:ℝ)-k
    let f := jacobi_fisher_iterate a b p k
    have two := (iterate a b ha hb h pw p (by omega) k kk).2.2.2
    change (q+a+b)*(q+a+b+1)*W (X*(X*f))=((q+a)*(q+a+1)+b*rone a b p*q*(q-1))*W f at two
    have three := ih kk
    change (q+a+b)*(q+a+b+1)*(q+a+b+2)*W (X*(X*(X*f)))=
      ((q+a)*(q+a+1)*(q+a+2)+b*rone a b p*q*(q-1)*(3*(q+a)-(q-2)*rtwo a b p))*W f at three
    have qq : (p:ℝ)-↑(k+1:ℕ)=q-1 := by unfold q;push_cast;ring
    have eq : jacobi_fisher_iterate a b p (k+1) = L a b f + C (q*(q+a+b-1))*f := rfl
    dsimp only
    rw [eq,qq,third_step h,(step h q f).1]
    linear_combination (q+a+b-1)*(3*(a+2))*two+(q+a+b-1)*(q-3)*three
end
end JF
namespace JF
noncomputable section
variable {a b : ℝ} {W : Func} {f g : ℝ[X]}

theorem good.slice (h : good W a b) (j : ℕ) : good (tilt W (X^j)) (a+j) b := by
  induction j with
  | zero => simpa only [Nat.cast_zero,add_zero,pow_zero,good,tilt_app,one_mul] using h
  | succ j ih =>
    simpa only [Nat.cast_succ,←add_assoc,pow_succ,good,tilt_app,mul_assoc] using ih.x

theorem monomial_unique (n : ℕ) (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (W : Func) (h : good W a b) (pw : 0<W 1) (f : ℝ[X]) (d : f.natDegree ≤ n)
    (zero : ∀ i ≤ n, W (X^i*f)=0) : f=0 := by
  induction n generalizing a b W f with
  | zero =>
    have z := zero 0 (by omega)
    rw [pow_zero,one_mul] at z
    have c := Nat.eq_zero_of_le_zero d
    have l : W (C (f.coeff 0)*1)=0 := by rw [mul_one,←eq_C_of_natDegree_eq_zero c,z]
    rw [cmul] at l
    rw [eq_C_of_natDegree_eq_zero c,(mul_eq_zero.mp l).resolve_right pw.ne',map_zero]
  | succ n ih =>
    have vanish (i) (hi : i ≤ n) : tilt W σ (X^i*derivative f)=0 := by
      have t := h.slice i f
      have r : X^i*(σ*derivative f+τ (a+i) b*f) = σ*(X^i*derivative f)+
          (C (a+i)*(X^i*f)-C (a+i+b)*(X^(i+1)*f)) := by unfold τ;rw [pow_succ];ring
      rw [tilt_app,r,map_add,map_sub,cmul,cmul,zero i (by omega),zero (i+1) (by omega)] at t
      simpa [tilt_app] using t
    have r := h.xy ha hb pw
    have e := ih _ _ (by positivity) (by positivity) _ r.1 r.2 _
      ((natDegree_derivative_le f).trans (by omega)) vanish
    have z := zero 0 (by omega)
    rw [pow_zero,one_mul] at z
    have eq (c : f.natDegree=0) : f=0 := by
      have l : W (C (f.coeff 0)*1)=0 := by rw [mul_one,←eq_C_of_natDegree_eq_zero c,z]
      rw [cmul] at l
      rw [eq_C_of_natDegree_eq_zero c,(mul_eq_zero.mp l).resolve_right pw.ne',map_zero]
    exact eq (derivative_eq_zero.mp e)

theorem good.pair (h : good W a b) (f : ℝ[X]) (s v c : ℝ)
    (til : good (tilt W f) v (a+b+3-v)) (norm : s*W f=c) :
    s*(a+b+3)*W (X*f)=v*c ∧
    s*(a+b+3)*(a+b+4)*W (X*(X*f))=v*(v+1)*c ∧
    s*(a+b+3)*(a+b+4)*(a+b+5)*W (X*(X*(X*f)))=v*(v+1)*(v+2)*c := by
  have r := til.mean
  have t := til.x.mean
  have u := til.x.x.mean
  simp only [tilt_app,mul_one] at r t u
  rw [mul_comm f X] at r
  rw [show f*(X*X)=X*(X*f) by ring,mul_comm f X] at t
  rw [show f*(X*(X*X))=X*(X*(X*f)) by ring,show f*(X*X)=X*(X*f) by ring] at u
  have one : s*(a+b+3)*W (X*f)=v*c := by linear_combination s*r+v*norm
  have two : s*(a+b+3)*(a+b+4)*W (X*(X*f))=v*(v+1)*c := by
    linear_combination s*(a+b+3)*t+(v+1)*one
  exact ⟨one,two,by linear_combination s*(a+b+3)*(a+b+4)*u+(v+2)*two⟩

structure Profile3 (W : Func) (s t : ℝ) (f : ℝ[X]) (c d e l : ℝ) : Prop where
  base : s*W f=c
  x : s*t*W (X*f)=d
  y : s*t*(t+1)*W (X*(X*f))=e
  z : s*t*(t+1)*(t+2)*W (X*(X*(X*f)))=l
variable {s t c d e l c' d' e' l' : ℝ}

theorem Profile3.add (u : Profile3 W s t f c d e l) (v : Profile3 W s t g c' d' e' l') :
    Profile3 W s t (f+g) (c+c') (d+d') (e+e') (l+l') := by
  constructor <;> simp only [mul_add X,map_add]
  · rw [mul_add,u.base,v.base]
  · rw [mul_add _ (W _) (W _),u.x,v.x]
  · rw [mul_add _ (W _) (W _),u.y,v.y]
  · rw [mul_add _ (W _) (W _),u.z,v.z]

theorem Profile3.mul (u : Profile3 W s t f c d e l) (r : ℝ) :
    Profile3 W s t (C r*f) (r*c) (r*d) (r*e) (r*l) := by
  constructor <;> simp only [mul_left_comm X (C r),cmul]
  · linear_combination r*u.base
  · linear_combination r*u.x
  · linear_combination r*u.y
  · linear_combination r*u.z

theorem Profile3.eq (u : Profile3 W s t f c d e l) (v : Profile3 W s t g c' d' e' l')
    (ps : 0<s) (pt : 0<t) (ha : 0<a) (hb : 0<b) (h : good W a b) (pw : W 1=1)
    (df : f.natDegree ≤ 3) (dg : g.natDegree ≤ 3)
    (a1 : c=c') (a2 : d=d') (a3 : e=e') (a4 : l=l') : f=g := by
  apply sub_eq_zero.mp
  apply monomial_unique 3 _ _ ha hb W h (pw.symm ▸ one_pos) _
    ((natDegree_sub_le _ _).trans (max_le df dg))
  intro i hi
  rw [mul_sub,map_sub,sub_eq_zero]
  interval_cases i
  · rw [pow_zero,one_mul,one_mul]
    apply mul_left_cancel₀ ps.ne'
    rw [u.base,v.base,a1]
  · rw [pow_one]
    apply mul_left_cancel₀ (show s*t ≠ 0 by positivity)
    rw [u.x,v.x,a2]
  · rw [sq,mul_assoc,mul_assoc X X g]
    apply mul_left_cancel₀ (show s*t*(t+1) ≠ 0 by positivity)
    rw [u.y,v.y,a3]
  · rw [pow_succ,sq,mul_assoc,mul_assoc X X,mul_assoc (X*X),mul_assoc X X]
    apply mul_left_cancel₀ (show s*t*(t+1)*(t+2) ≠ 0 by positivity)
    rw [u.z,v.z,a4]

theorem forms (h : good W a b) (pw : W 1=1) :
    let s := (a+b)*(a+b+1)*(a+b+2)
    let P : ℕ → ℕ → ℝ[X] := fun i j : ℕ => X^i*(1-X)^j
    let M := fun (f : ℝ[X]) (v m : ℝ) =>
      Profile3 W s (a+b+3) f m (v*m) (v*(v+1)*m) (v*(v+1)*(v+2)*m)
    M (P 3 0) (a+3) (a*(a+1)*(a+2)) ∧ M (P 2 1) (a+2) (a*(a+1)*b) ∧
    M (P 1 2) (a+1) (a*b*(b+1)) ∧ M (P 0 3) a (b*(b+1)*(b+2)) := by
  intro s P M
  have make (f : ℝ[X]) (v m : ℝ) (til : good (tilt W f) v (a+b+3-v)) (norm : s*W f=m) :
      M f v m := by
    obtain ⟨l,u,k⟩ := h.pair _ _ _ _ til norm
    rw [show a+b+4=a+b+3+1 by ring] at u k
    rw [show a+b+5=a+b+3+2 by ring] at k
    exact ⟨norm,l,u,k⟩
  have y := (h.first pw).1
  obtain ⟨r,j,xy⟩ := h.second pw
  have yy : (a+b)*(a+b+1)*W ((1-X)*(1-X))=b*(b+1) := by
    rw [show (1-X:ℝ[X])*(1-X)=1-X-(1-X)*X by ring,map_sub]
    linear_combination (a+b+1)*y-j
  have cm (A B : ℝ) (U : Func) (w : good U A B) :
      (A+B)*U X=A*U 1 ∧ (A+B)*U (1-X)=B*U 1 := by
    exact ⟨w.mean,by rw [map_sub];linarith only [w.mean]⟩
  refine ⟨make _ _ _ ?_ ?_,make _ _ _ ?_ ?_,make _ _ _ ?_ ?_,make _ _ _ ?_ ?_⟩
  · rw [show a+b+3-(a+3)=b by ring]
    simpa only [P,pow_zero,mul_one,Nat.cast_ofNat] using h.slice 3
  · have z := h.x.x.mean
    simp only [tilt_app,mul_one] at z
    simp only [P,pow_zero,mul_one,show (X:ℝ[X])^3=X*(X*X) by ring,s]
    linear_combination (a+b)*(a+b+1)*z+(a+2)*r
  · rw [show a+b+3-(a+2)=b+1 by ring]
    simpa only [good,P,pow_one,sq,tilt_app,mul_assoc,show a+1+1=a+2 by ring] using h.x.x.y
  · rw [show P 2 1=(1-X)*(X*X) by unfold P;ring]
    exact xy
  · rw [show a+b+3-(a+1)=b+2 by ring]
    simpa only [good,P,pow_one,sq,tilt_app,mul_assoc,show b+1+1=b+2 by ring] using h.x.y.y
  · have z := h.y.y.mean
    simp only [tilt_app,mul_one] at z
    rw [show P 1 2=(1-X)*((1-X)*X) by unfold P;ring]
    unfold s
    linear_combination (a+b)*(a+b+1)*z+a*yy
  · rw [show a+b+3-a=b+3 by ring]
    simpa only [good,P,pow_zero,one_mul,pow_succ,pow_one,mul_assoc,tilt_app,show b+1+1+1=b+3 by ring] using h.y.y.y
  · have z := (cm _ _ _ h.y.y).2
    simp only [tilt_app,mul_one] at z
    rw [show P 0 3=(1-X)*((1-X)*(1-X)) by unfold P;ring]
    unfold s
    linear_combination (a+b)*(a+b+1)*z+(b+2)*yy
end
end JF
namespace JF
noncomputable section
variable {a b : ℝ} {W : Func}

def lead (a b R H : ℝ) := (1+3*b*R-b*R*H)/(a*(a+1)*(a+2))
def cross (a b R H : ℝ) := 3*(b*R*H-2*b*R)/(a*(a+1)*b)
def mid (a b R H : ℝ) := 3*(b*R-b*R*H)/(a*b*(b+1))
def last (b R H : ℝ) := b*R*H/(b*(b+1)*(b+2))

theorem cubic_solve (ha : 0<a) (hb : 0<b) (h : good W a b) (pw : W 1=1) (f : ℝ[X])
    (df : f.natDegree ≤ 3) (R H : ℝ) (pf : 0<W f)
    (u : (3+a+b)*W (X*f)=(3+a)*W f)
    (v : (3+a+b)*(3+a+b+1)*W (X*(X*f))=((3+a)*(3+a+1)+b*R*3*(3-1))*W f)
    (w : (3+a+b)*(3+a+b+1)*(3+a+b+2)*W (X*(X*(X*f)))=
      ((3+a)*(3+a+1)*(3+a+2)+b*R*3*(3-1)*(3*(3+a)-(3-2)*H))*W f) :
    ∃ c : ℝ, 0<c ∧ ∀ x : ℝ, f.eval x =
      c*(lead a b R H*x^3+cross a b R H*x^2*(1-x)+mid a b R H*x*(1-x)^2+last b R H*(1-x)^3) := by
  let s := (a+b)*(a+b+1)*(a+b+2)
  let c := s*W f
  have p : Profile3 W s (a+b+3) f c ((3+a)*c) (((3+a)*(3+a+1)+b*R*3*(3-1))*c)
      (((3+a)*(3+a+1)*(3+a+2)+b*R*3*(3-1)*(3*(3+a)-(3-2)*H))*c) := by
    unfold c
    exact ⟨rfl,by linear_combination s*u,by linear_combination s*v,by linear_combination s*w⟩
  obtain ⟨f0,f1,f2,f3⟩ := forms h pw
  have recast {i m : ℝ} {g : ℝ[X]}
      (q : Profile3 W s (a+b+3) g m (i*m) (i*(i+1)*m) (i*(i+1)*(i+2)*m))
      (r z : ℝ) (res : r*m=z) :
      Profile3 W s (a+b+3) (C r*g) z (i*z) (i*(i+1)*z) (i*(i+1)*(i+2)*z) := by
    rw [←res]
    convert q.mul r using 1 <;> ring
  have p0 := recast f0 (lead a b R H) (1+3*b*R-b*R*H) (div_mul_cancel₀ _ (by positivity))
  have p1 := recast f1 (cross a b R H) (3*(b*R*H-2*b*R)) (div_mul_cancel₀ _ (by positivity))
  have p2 := recast f2 (mid a b R H) (3*(b*R-b*R*H)) (div_mul_cancel₀ _ (by positivity))
  have p3 := recast f3 (last b R H) (b*R*H) (div_mul_cancel₀ _ (by positivity))
  have q := (((p0.add p1).add p2).add p3).mul c
  have dg (i j : ℕ) (d : i+j=3) (k : ℝ) : (C k*(X^i*(1-X)^j)).natDegree ≤ 3 := by
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow,natDegree_pow]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left j (natDegree_sub_le (1:ℝ[X]) X)) i).trans
      (by simpa using d.le)
  have eq := p.eq q (by unfold s;positivity) (by positivity) ha hb h pw df
    ((natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (dg 3 0 rfl _) (dg 2 1 rfl _)))
        (dg 1 2 rfl _))) (dg 0 3 rfl _)))) (by ring) (by ring) (by ring) (by ring)
  refine ⟨c,by unfold c s;positivity,fun x => ?_⟩
  rw [eq]
  simp only [eval_mul,eval_C,eval_pow,eval_X,eval_sub,eval_one,eval_add]
  ring
end
end JF

theorem jacobi_fisher_last_cubic_formula (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (p : ℕ) (hp : 4 ≤ p) :
    let m := ((p/2:ℕ):ℝ)
    let e := ((p%2:ℕ):ℝ)
    let R := (2*m*(m+a+e-1))/(((p:ℝ)+a+b-1)*p*(p-1))
    let H := (3*(m-1)*(m+a+e-2))/(((p:ℝ)+a+b-2)*(p-2))
    ∃ c : ℝ, 0<c ∧ ∀ x : ℝ, (jacobi_fisher_iterate a b p (p-3)).eval x =
      c*((1+3*b*R-b*R*H)/(a*(a+1)*(a+2))*x^3+
      3*(b*R*H-2*b*R)/(a*(a+1)*b)*x^2*(1-x)+
      3*(b*R-b*R*H)/(a*b*(b+1))*x*(1-x)^2+b*R*H/(b*(b+1)*(b+2))*(1-x)^3) := by
  intro m e R H
  obtain ⟨W,pw,h⟩ := JF.exists_weight ha hb
  have h0 : 0<W 1 := pw.symm ▸ one_pos
  have v := JF.iterate a b ha hb h h0 p (by omega) (p-3) (by omega)
  have w := JF.third a b ha hb h h0 p hp (p-3) (by omega)
  dsimp only at v w
  have d : (p:ℝ)-↑(p-3:ℕ)=3 := by rw [Nat.cast_sub (by omega : 3 ≤ p)];push_cast;ring
  rw [show p-(p-3)=3 by omega,d] at v
  rw [d] at w
  exact JF.cubic_solve ha hb h pw _ v.1 R H v.2.1 v.2.2.1 v.2.2.2 w
