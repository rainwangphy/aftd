import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherFirstIterateIffCubic
import AFTD.Kb.Tcs.Monomial
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# jacobi_fisher_last_three_formulas

Topic: combinatorics   Node: b7f2561f9163

Provenance: original. Related work: OP-3727, the proposed two-parameter generalization of the angular tests motivated by arXiv:2612.17520, Section 4. Construct the beta moment functional algebraically. Use the differential equation to prove orthogonality and positivity of the squared norm. Integrate xP′−mP and its linear multiple against P with the shifted weight. The two resulting moments propagate by the self-adjoint operator down to degree two, where they determine the polynomial up to scale.

For all a,b>0 and p=2m+e≥2 set T=2m(m+a+e−1)/[(p+a+b−1)p(p−1)]. The iterate at k=p−2 is a positive constant times (b+1)x²+T[(a+b+1)(a+b+2)x²−2(a+1)(a+b+1)x+a(a+1)]. Those at k=p−1,p are r x and r a for a common r>0. At order p=2m+e, e=0 or 1, the initial polynomial is x^e times the square of P_m^(b,a−1+e)(2x−1). At step k, q=p−k, apply x(1−x) times the second derivative, plus [a−(a+b)x] times the first derivative, plus q(q+a+b−1) times the polynomial.
-/

open Polynomial Finset
set_option maxHeartbeats 2200000
set_option maxRecDepth 2800
noncomputable section
namespace JF
abbrev Func := ℝ[X] →ₗ[ℝ] ℝ
def σ : ℝ[X] := X*(1-X)
def τ (a b : ℝ) : ℝ[X] := C a - C (a+b)*X
def L (a b : ℝ) (f : ℝ[X]) := σ*derivative (derivative f)+τ a b*derivative f
def good (W : Func) (a b : ℝ) := ∀ f : ℝ[X], W (σ*derivative f+τ a b*f)=0
def tilt (W : Func) (d : ℝ[X]) : Func where
  toFun f := W (d*f)
  map_add' f g := by rw [mul_add,map_add]
  map_smul' c f := by simp
def ρ (a b : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (a+n)*ρ a b n/(a+b+n)

variable {W : Func} {a b : ℝ}
@[simp] theorem cmul (F : Func) (c : ℝ) (f : ℝ[X]) :
    F (C c*f) = c*F f := by rw [←smul_eq_C_mul,map_smul,smul_eq_mul]
@[simp] theorem tilt_app (F : Func) (d f : ℝ[X]) : tilt F d f = F (d*f) := rfl

theorem exists_weight (ha : 0<a) (hb : 0<b) : ∃ W : Func, W 1=1 ∧ good W a b := by
  let F : ℕ → ℝ →ₗ[ℝ] ℝ := fun j => ρ a b j • LinearMap.id
  let w : Func := Polynomial.lsum F
  have ev (i : ℕ) (c : ℝ) : w (C c*X^i)=ρ a b i*c := by
    rw [C_mul_X_pow_eq_monomial]
    change (monomial i c).sum (fun j d => F j d)=_
    rw [sum_monomial_index c _ (by simp)]
    rfl
  refine ⟨w,by simpa [ρ] using ev 0 1,?_⟩
  intro f
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add derivative,mul_add,mul_add,add_add_add_comm,map_add,hp,hq,add_zero]
  | monomial i c =>
    rw [←C_mul_X_pow_eq_monomial]
    have mono : X*derivative (C c*X^i)=C (i:ℝ)*(C c*X^i) := by
      cases i with
      | zero => simp
      | succ i => rw [derivative_mul,derivative_C,derivative_X_pow,Nat.add_sub_cancel,pow_succ];ring
    have d : σ*derivative (C c*X^i)+τ a b*(C c*X^i) =
        C (a+(i:ℝ))*(C c*X^i)-C (a+b+i)*(C c*X^(i+1)) := by
      unfold σ τ
      rw [mul_comm X (1-X),mul_assoc,mono,pow_succ]
      simp only [map_add]
      ring
    rw [d,map_sub,cmul,ev,cmul,ev,ρ]
    field_simp
    <;> ring

theorem good.x (h : good W a b) : good (tilt W X) (a+1) b := by
  intro f
  rw [tilt_app,show X*(σ*derivative f+τ (a+1) b*f)=σ*derivative (X*f)+τ a b*(X*f) by
    simp [σ,τ,derivative_mul];ring]
  exact h _

theorem good.y (h : good W a b) : good (tilt W (1-X)) a (b+1) := by
  intro f
  rw [tilt_app,show (1-X)*(σ*derivative f+τ a (b+1)*f)=σ*derivative ((1-X)*f)+τ a b*((1-X)*f) by
    simp [σ,τ,derivative_mul];ring]
  exact h _

theorem good.mean (h : good W a b) : (a+b)*W X=a*W 1 := by
  have e := h 1
  simp only [τ,derivative_one,mul_zero,zero_add,sub_mul,mul_one (C (a+b)*X)] at e
  rw [map_sub,cmul,cmul] at e
  linarith

theorem good.xy (h : good W a b) (ha : 0<a) (hb : 0<b) (pos : 0 < W 1) :
    good (tilt W σ) (a+1) (b+1) ∧ 0 < tilt W σ 1 := by
  have eq : tilt W σ = tilt (tilt W X) (1-X) := by apply LinearMap.ext; intro f; simp [σ,mul_assoc]
  rw [eq]
  refine ⟨h.x.y,?_⟩
  have wx : 0 < W X := pos_of_mul_pos_right (h.mean.symm ▸ mul_pos ha pos) (by positivity : 0 ≤ a+b)
  have e := h.x.mean
  simp only [tilt_app,mul_one] at e
  simp only [tilt_app,mul_one,map_sub]
  apply pos_of_mul_pos_right _ (by positivity : 0 ≤ a+1+b)
  linarith only [e,mul_pos hb wx]

theorem good.parts (h : good W a b) (f g : ℝ[X]) :
    W (L a b f*g) = -W (σ*derivative f*derivative g) := by
  apply eq_neg_of_add_eq_zero_left
  rw [←map_add,show L a b f*g+σ*derivative f*derivative g =
      σ*derivative (derivative f*g)+τ a b*(derivative f*g) by
        rw [derivative_mul];unfold L;ring]
  exact h _

theorem good.adj (h : good W a b) (f g : ℝ[X]) :
    W (L a b f*g)=W (f*L a b g) := by
  rw [mul_comm f,h.parts,h.parts,show σ*derivative f*derivative g=σ*derivative g*derivative f by ring]

theorem lower_deriv (f : ℝ[X]) (a b : ℝ) :
    derivative (L a b f) = L (a+1) (b+1) (derivative f)-C (a+b)*derivative f := by
  simp [L,σ,τ,derivative_mul]
  ring

theorem eigen_sq (m : ℕ) (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (W : Func) (h : good W a b) (pos : 0 < W 1) (f : ℝ[X]) (deg : f.natDegree ≤ m) (nz : f≠0)
    (eig : L a b f= -C ((m:ℝ)*(m+a+b-1))*f) : 0 < W (f^2) := by
  induction m generalizing W f a b with
  | zero =>
    have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero deg)
    have nf : f.coeff 0 ≠ 0 := by intro ez;rw [eq,ez,map_zero] at nz;exact nz rfl
    rw [eq,←map_pow,←mul_one (C _),cmul]
    positivity
  | succ m ih =>
    have d := congrArg derivative eig
    rw [lower_deriv] at d
    let t := ((m+1:ℕ):ℝ)*(((m+1:ℕ):ℝ)+a+b-1)
    have dr : L (a+1) (b+1) (derivative f) =
        -C ((m:ℝ)*(m+(a+1)+(b+1)-1))*derivative f := by
      rw [sub_eq_iff_eq_add.mp d]
      simp [derivative_mul];ring
    obtain ⟨hy,py⟩ := h.xy ha hb pos
    have pt : 0 < t := by unfold t;push_cast;apply mul_pos (by positivity);linarith
    have nd : derivative f ≠ 0 := by
      intro e
      have s : L a b f=0 := by simp [L,e]
      rw [eig] at s
      exact (mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr pt.ne')) nz) s
    have z := ih _ _ (by positivity) (by positivity) _ hy py _ ((natDegree_derivative_le f).trans (by omega)) nd dr
    have id := h.parts f f
    rw [eig,mul_assoc,neg_mul,map_neg,cmul,neg_inj,mul_assoc σ,←sq,←sq] at id
    apply pos_of_mul_pos_right _ pt.le
    rw [show t*W (f^2)=W (σ*(derivative f)^2) from id]
    exact z

end JF
end
namespace JF
noncomputable section
variable {a b : ℝ} {W : Func}

theorem power_lower (a b : ℝ) (j : ℕ) :
    L a b (X^(j+1)) =
      C (((j:ℝ)+1)*(j+a))*X^j-C (((j:ℝ)+1)*(j+a+b))*X^(j+1) := by
  unfold L σ τ
  rw [derivative_X_pow,derivative_mul,derivative_C,zero_mul,zero_add]
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,map_mul,map_add,map_one]
  have d : X*derivative (X^j : ℝ[X])=C (j:ℝ)*X^j := by
    cases j with
    | zero => simp
    | succ j => rw [derivative_X_pow,Nat.add_sub_cancel,pow_succ];ring
  rw [pow_succ]
  linear_combination (1-X)*(C (j:ℝ)+1)*d

theorem orth (h : good W a b) (ha : 0 < a) (hb : 0 < b) (m : ℕ)
    (f : ℝ[X]) (eig : L a b f= -C ((m:ℝ)*(m+a+b-1))*f)
    (g : ℝ[X]) (lo : ∀ j, m ≤ j → g.coeff j=0) : W (f*g)=0 := by
  have mono (i : ℕ) (l : i < m) : W (f*X^i)=0 := by
    induction i with
    | zero =>
      have r := h.adj f 1
      have z : L a b 1=0 := by simp [L]
      rw [eig,neg_mul,mul_one,map_neg,cmul,z,mul_zero,map_zero,neg_eq_zero] at r
      have mp : (1:ℝ) ≤ m := by exact_mod_cast l
      rw [pow_zero,mul_one]
      exact (mul_eq_zero.mp r).resolve_left (ne_of_gt (mul_pos (by linarith) (by linarith)))
    | succ i ih =>
      have s := ih (by omega)
      have r := h.adj f (X^(i+1))
      rw [eig,mul_assoc,neg_mul,map_neg,cmul,power_lower,mul_sub f,mul_left_comm f (C _) _,
          mul_left_comm f (C (((i:ℝ)+1)*(i+a+b))) _,map_sub,cmul,cmul,s] at r
      have e : (m:ℝ) > i+1 := by exact_mod_cast l
      have q : 0 < ((m:ℝ)-(i+1))*(m+i+a+b) := mul_pos (by linarith) (by positivity)
      apply (mul_eq_zero.mp (show ((m:ℝ)-(i+1))*(m+i+a+b)*W (f*X^(i+1))=0 by
        linarith only [r])).resolve_left q.ne'
  rw [g.as_sum_range_C_mul_X_pow,mul_sum,map_sum]
  apply sum_eq_zero
  intro i _
  rcases lt_or_ge i m with hi|hi
  · rw [mul_left_comm f,cmul,mono _ hi,mul_zero]
  simp [lo _ hi]

theorem euler_coeff (f : ℝ[X]) (j : ℕ) :
    (X*derivative f).coeff j=(j:ℝ)*f.coeff j := by
  cases j with
  | zero => simp
  | succ n => rw [coeff_X_mul,coeff_derivative];push_cast;ring

theorem two_mom (h : good W a b) (ha : 0 < a) (hb : 0 < b)
    (m : ℕ) (pm : 1 ≤ m) (f : ℝ[X]) (deg : f.natDegree ≤ m) (nz : f ≠ 0)
    (eig : L a (b+1) f= -C ((m:ℝ)*(m+a+b))*f) :
    let z := W (f^2)
    let u := W (X*f^2)
    let v := W (X*(X*f^2))
    let d := 2*(m:ℝ)+a+b
    let r := (m:ℝ)*(m+a-1)/(d-1)
    0 < W 1 → 0 < z ∧ d*u=(2*m+a)*z ∧
      (d+1)*v=(2*m+a+1)*u+2*r*(z-u) := by
  intro z u v d r pw
  have eig' : L a (b+1) f= -C ((m:ℝ)*(m+a+(b+1)-1))*f := by
    rw [show (m:ℝ)+a+(b+1)-1=m+a+b by ring,eig]
  let g := X*derivative f-C (m:ℝ)*f
  have low (j) (hj : m ≤ j) : g.coeff j=0 := by
    unfold g
    rw [coeff_sub,euler_coeff,coeff_C_mul]
    rcases eq_or_lt_of_le hj with e|e
    · rw [e,sub_self]
    simp [coeff_eq_zero_of_natDegree_lt (deg.trans_lt e)]
  have lo2 (j) (hj : m ≤ j) : (X*g-C r*f).coeff j=0 := by
    rw [coeff_sub,coeff_C_mul]
    rcases j with _|j
    · omega
    rw [coeff_X_mul]
    rcases eq_or_lt_of_le hj with e|e
    · subst m
      have t := JacobiFirstIterate.coeff_rec f a (a+(b+1))
        ((↑(j+1:ℕ):ℝ)*((↑(j+1:ℕ):ℝ)+a+b)) (by
          change L a (b+1) f+C _*f=0
          rw [eig,neg_mul,neg_add_cancel]) j
      unfold g
      rw [coeff_sub,euler_coeff,coeff_C_mul]
      unfold r d
      push_cast at t ⊢
      have dj : 0 < 2*((j:ℝ)+1)+a+b-1 := by linarith
      rw [sub_eq_zero,div_mul_eq_mul_div,eq_div_iff dj.ne']
      <;> linarith only [t]
    rw [low j (by omega),coeff_eq_zero_of_natDegree_lt (deg.trans_lt e),mul_zero,sub_self]
  have o1 := orth h.y ha (by positivity) m f eig' g low
  have o2 := orth h.y ha (by positivity) m f eig' _ lo2
  have eq₁ : (1-X)*(f*g) = σ*(derivative f*f)-C (m:ℝ)*(f^2-X*f^2) := by
    unfold g σ;ring
  have eq₂ : (1-X)*(f*(X*g-C r*f)) =
      σ*(X*(derivative f*f))-C (m:ℝ)*(X*f^2-X*(X*f^2))-C r*(f^2-X*f^2) := by
    unfold g σ;ring
  rw [tilt_app,eq₁,map_sub,cmul,map_sub,sub_eq_zero] at o1
  rw [tilt_app,eq₂,map_sub,map_sub,cmul,cmul,map_sub,map_sub] at o2
  have q₁ := h (f^2)
  have q₂ := h (X*f^2)
  rw [show σ*derivative (f^2)+τ a b*f^2 =
      C 2*(σ*(derivative f*f))+C a*f^2-C (a+b)*(X*f^2) by
        simp [τ,derivative_pow];ring,map_sub,map_add,cmul,cmul,cmul,o1] at q₁
  rw [show σ*derivative (X*f^2)+τ a b*(X*f^2) =
      C 2*(σ*(X*(derivative f*f)))+C (a+1)*(X*f^2)-C (a+b+1)*(X*(X*f^2)) by
        simp [σ,τ,derivative_mul,derivative_pow];ring,map_sub,map_add,cmul,cmul,cmul] at q₂
  have one : d*u=(2*m+a)*z := by unfold d u z;linarith only [q₁]
  have two : (d+1)*v=(2*m+a+1)*u+2*r*(z-u) := by unfold d v u z;linarith only [q₂,o2]
  have hy : 0 < tilt W (1-X) 1 := by
    simp only [tilt_app,mul_one,map_sub]
    apply pos_of_mul_pos_right _ (by positivity : 0 ≤ a+b)
    linarith only [h.mean,mul_pos hb pw]
  have hy' := eigen_sq m _ _ ha (by positivity) _ h.y hy f deg nz eig'
  rw [tilt_app,sub_mul,one_mul,map_sub] at hy'
  refine ⟨?_,one,two⟩
  change 0 < z-u at hy'
  apply pos_of_mul_pos_right _ hb.le
  unfold d at one
  linarith only [one,mul_pos (by positivity : 0 < 2*(m:ℝ)+a+b) hy']
end
end JF
namespace JF
noncomputable section
variable {a b : ℝ} {W : Func}

theorem upper (m : ℕ) (b c : ℝ) :
    (shifted_jacobi_polynomial m b c).natDegree ≤ m := by
  unfold shifted_jacobi_polynomial
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have h := mem_range.mp hj
  apply natDegree_mul_le.trans
  have l : ((X-1:ℝ[X])^j).natDegree ≤ j := by
    rw [natDegree_pow];exact (Nat.mul_le_mul_left j (natDegree_sub_le (X:ℝ[X]) 1)).trans (by simp)
  apply (Nat.add_le_add ((natDegree_C_mul_le _ _).trans l) le_rfl).trans
  rw [natDegree_X_pow]
  omega

theorem pos_choose (m : ℕ) (b : ℝ) (hb : 0 < b) : 0 < Ring.choose (m+b) m := by
  have aux (n : ℕ) (h : n ≤ m) : 0 < Ring.choose (m+b) n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have ch (y : ℝ) (r : ℕ) :
          Ring.choose y (r+1) * ((r:ℝ)+1) = Ring.choose y r * (y-r) := by
        rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right, smeval_mul]
        simp [smeval_sub, smeval_X, smeval_natCast, Nat.factorial_succ]
        field_simp
      have h' : (n:ℝ) < m := by exact_mod_cast h
      apply pos_of_mul_pos_left _ (by positivity : 0 ≤ (n:ℝ)+1)
      rw [ch]
      exact mul_pos (ih (by omega)) (by linarith)
  exact aux m le_rfl

theorem initial (a b : ℝ) (ha : 0<a) (hb : 0<b) (h : good W a b) (pw : 0<W 1)
    (p : ℕ) (hp : 2 ≤ p) :
    let m := ((p/2:ℕ):ℝ)
    let e := ((p%2:ℕ):ℝ)
    let R := (2*m*(m+a+e-1))/(((p:ℝ)+a+b-1)*p*(p-1))
    let f := jacobi_fisher_iterate a b p 0
    let z := W f
    let u := W (X*f)
    let v := W (X*(X*f))
    f.natDegree ≤ p ∧ 0<z ∧ (p+a+b)*u=(p+a)*z ∧
      (p+a+b)*(p+a+b+1)*v=((p+a)*(p+a+1)+b*R*p*(p-1))*z := by
  intro m e R f z u v
  let P := shifted_jacobi_polynomial (p/2) b (a-1+e)
  have deg : P.natDegree ≤ p/2 := upper _ _ _
  have nz : P ≠ 0 := by
    have eq : P.eval 1 = Ring.choose (m+b) (p/2) := by
      unfold P shifted_jacobi_polynomial
      rw [eval_finsetSum,sum_eq_single 0]
      · simp [m]
      · intro i _ ne
        simp [zero_pow ne]
      simp
    intro ez
    have r := pos_choose (p/2) b hb
    change 0 < Ring.choose (m+b) (p/2) at r
    rw [←eq,ez,eval_zero] at r
    exact lt_irrefl _ r
  have eig : L (a+e) (b+1) P= -C (m*(m+(a+e)+b))*P := by
    have j := JacobiFirstIterate.jacobi_ode (p/2) b (a-1+e)
    rw [show a-1+e+1=a+e by ring,show (↑(p/2:ℕ):ℝ)+(a+e)+(b+1)-1=m+(a+e)+b by unfold m;ring] at j
    exact (eq_neg_of_add_eq_zero_left j).trans (neg_mul _ _).symm
  have t : good (tilt W (X^(p%2))) (a+e) b ∧ 0<tilt W (X^(p%2)) 1 := by
    rcases (show p%2=0 ∨ p%2=1 by omega) with u|u
    · simp only [u,e,Nat.cast_zero,add_zero,pow_zero,good,tilt_app,one_mul]
      exact ⟨h,pw⟩
    simp only [e,u,pow_one,Nat.cast_one,tilt_app,mul_one]
    exact ⟨h.x,pos_of_mul_pos_right (h.mean.symm ▸ mul_pos ha pw) (by positivity : 0 ≤ a+b)⟩
  have up : 1 ≤ p/2 := by omega
  have ep : 0 ≤ e := by unfold e;positivity
  obtain ⟨pz,one,two⟩ := two_mom t.1 (by positivity) hb _ up P deg nz eig t.2
  have ps : 2*m+(a+e)+b=(p:ℝ)+a+b := by
    have e1 : 2*m+e=p := by unfold m e;exact_mod_cast (show 2*(p/2)+p%2=p by omega)
    linarith
  have eq : f=X^(p%2)*P^2 := rfl
  rw [ps,show 2*m+(a+e)=(p:ℝ)+a by linarith] at one two
  simp only [tilt_app,←eq,
    show (X:ℝ[X])^(p%2)*(X*P^2)=X*f by rw [eq];ring,
    show (X:ℝ[X])^(p%2)*(X*(X*P^2))=X*(X*f) by rw [eq];ring] at pz one two
  refine ⟨?_,pz,one,?_⟩
  · rw [eq]
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow,natDegree_pow]
    omega
  let r := m*(m+(a+e)-1)/((p:ℝ)+a+b-1)
  have lr : R*p*(p-1)=2*r := by
    have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp
    have pp : 0 < (p:ℝ)-1 := by linarith
    have pp' : 0 < (p:ℝ)+a+b-1 := by linarith
    unfold R r
    field_simp
    <;> ring
  rw [mul_assoc b R,mul_assoc b (R*p),lr]
  change ((p:ℝ)+a+b)*u=(p+a)*z at one
  change ((p:ℝ)+a+b+1)*v=(p+a+1)*u+2*r*(z-u) at two
  linear_combination ((p:ℝ)+a+b)*two + ((p:ℝ)+a+1-2*r)*one

end
end JF
namespace JF
noncomputable section
variable {a b : ℝ} {W : Func}

theorem lower (q : ℕ) (a b : ℝ) (f : ℝ[X]) (dim : f.natDegree ≤ q+1) :
    (L a b f+C (((q:ℝ)+1)*(q+a+b))*f).natDegree ≤ q := by
  let c : ℝ := ((q:ℝ)+1)*(q+a+b)
  have eq (j : ℕ) : (L a b f+C c*f).coeff j =
      ((j:ℝ)+1)*(a+j)*f.coeff (j+1)+(c-j*(j-1)-(a+b)*j)*f.coeff j := by
    have e : L a b f+C c*f = X*derivative (derivative f) - X*(X*derivative (derivative f))
        + C a*derivative f - C (a+b)*(X*derivative f) + C c*f := by unfold L σ τ;ring
    rw [e]
    rcases j with _ | _ | j
    · simp [coeff_derivative]
    · have e2 : (X*(X*derivative (derivative f))).coeff 1=0 := by
        rw [show (1:ℕ)=0+1 from rfl,coeff_X_mul,coeff_X_mul_zero]
      simp [coeff_derivative,-map_add,coeff_X_mul,e2];ring
    · simp [coeff_derivative,-map_add,coeff_X_mul];ring
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [eq,coeff_eq_zero_of_natDegree_lt (show f.natDegree < j+1 by omega),mul_zero,zero_add]
  rcases eq_or_lt_of_le (show q+1 ≤ j from hj) with e|e
  · subst j;unfold c;push_cast;ring
  rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree < j by omega),mul_zero]

theorem step (h : good W a b) (q : ℝ) (f : ℝ[X]) :
    let g := L a b f+C (q*(q+a+b-1))*f
    W g=q*(q+a+b-1)*W f ∧
    W (X*g)=a*W f+(q-1)*(q+a+b)*W (X*f) ∧
    W (X*(X*g))=2*(a+1)*W (X*f)+(q-2)*(q+a+b+1)*W (X*(X*f)) := by
  intro g
  have zero : W (L a b f)=0 := h (derivative f)
  have one : W (X*L a b f)=a*W f-(a+b)*W (X*f) := by
    rw [mul_comm X,h.adj,show f*L a b X=C a*f-C (a+b)*(X*f) by simp [L,τ];ring,
      map_sub,cmul,cmul]
  have two : W (X*(X*L a b f))=2*(a+1)*W (X*f)-2*(a+b+1)*W (X*(X*f)) := by
    rw [←mul_assoc,←sq,mul_comm _ (L _ _ _),h.adj,
      show f*L a b (X^2)=C (2*(a+1))*(X*f)-C (2*(a+b+1))*(X*(X*f)) by
        simp [L,σ,τ,derivative_pow,derivative_mul];ring,map_sub,cmul,cmul]
  unfold g
  refine ⟨by rw [map_add,cmul,zero,zero_add],?_,?_⟩
  · rw [mul_add,mul_left_comm X (C _),map_add,one,cmul]
    ring
  rw [mul_add,mul_add,mul_left_comm X (C _),mul_left_comm X (C _),map_add,two,cmul]
  ring

theorem transport {q a b R z u v : ℝ}
    (one : (q+a+b)*u=(q+a)*z)
    (two : (q+a+b)*(q+a+b+1)*v=((q+a)*(q+a+1)+b*R*q*(q-1))*z) :
    let z' := q*(q+a+b-1)*z
    let u' := a*z+(q-1)*(q+a+b)*u
    let v' := 2*(a+1)*u+(q-2)*(q+a+b+1)*v
    (q-1+a+b)*u'=(q-1+a)*z' ∧
    (q-1+a+b)*(q-1+a+b+1)*v'=((q-1+a)*(q-1+a+1)+b*R*(q-1)*(q-1-1))*z' := by
  dsimp only
  constructor
  · linear_combination (q+a+b-1)*(q-1)*one
  linear_combination (q+a+b-1)*(2*(a+1))*one+(q+a+b-1)*(q-2)*two

theorem iterate (a b : ℝ) (ha : 0<a) (hb : 0<b) (h : good W a b) (pw : 0<W 1)
    (p : ℕ) (hp : 2 ≤ p) (k : ℕ) (hk : k ≤ p) :
    let m := ((p/2:ℕ):ℝ)
    let e := ((p%2:ℕ):ℝ)
    let R := (2*m*(m+a+e-1))/(((p:ℝ)+a+b-1)*p*(p-1))
    let f := jacobi_fisher_iterate a b p k
    let q := (p:ℝ)-k
    let z := W f
    let u := W (X*f)
    let v := W (X*(X*f))
    f.natDegree ≤ p-k ∧ 0<z ∧ (q+a+b)*u=(q+a)*z ∧
      (q+a+b)*(q+a+b+1)*v=((q+a)*(q+a+1)+b*R*q*(q-1))*z := by
  induction k with
  | zero => simpa using initial a b ha hb h pw p hp
  | succ k ih =>
    obtain ⟨deg,pz,one,two⟩ := ih (by omega)
    let q := (p:ℝ)-k
    have ql : 1 ≤ q := by unfold q;rw [le_sub_iff_add_le',←Nat.cast_succ];exact_mod_cast hk
    have qq : (p:ℝ)-↑(k+1:ℕ)=q-1 := by unfold q;push_cast;ring
    let f := jacobi_fisher_iterate a b p k
    have eq : jacobi_fisher_iterate a b p (k+1) = L a b f + C (q*(q+a+b-1))*f := rfl
    obtain ⟨s,t,r⟩ := step h q f
    let l := p-(k+1)
    have jl : p-k=l+1 := by unfold l;omega
    have el : q=(l:ℝ)+1 := by unfold q; rw [←Nat.cast_sub (by omega : k ≤ p),jl];push_cast;rfl
    dsimp only
    rw [eq,qq,s,t,r]
    refine ⟨?_,mul_pos (mul_pos (by linarith) (by linarith)) pz,transport one two⟩
    rw [el,show (l:ℝ)+1+a+b-1=l+a+b by ring]
    rw [jl] at deg
    exact lower l a b _ deg
end
end JF
namespace JF
noncomputable section
variable {a b : ℝ} {W : Func}

theorem good.bias (h : good W a b) (f : ℝ[X]) (q : ℝ) :
    W ((1-X)*(X*derivative f-C q*f)) = (a+b+q)*W (X*f)-(a+q)*W f := by
  have e := h f
  rw [show (1-X)*(X*derivative f-C q*f) = σ*derivative f+τ a b*f+
    (C (a+b+q)*(X*f)-C (a+q)*f) by unfold σ τ;simp;ring,
    map_add,e,zero_add,map_sub,cmul,cmul]

theorem good.first (h : good W a b) (pw : W 1=1) :
    (a+b)*W (1-X)=b ∧ (a+b)*W X=a := by
  have e := h.mean
  rw [pw,mul_one] at e
  constructor
  · rw [map_sub,pw];linarith only [e]
  exact e

theorem good.second (h : good W a b) (pw : W 1=1) :
    (a+b)*(a+b+1)*W (X*X)=a*(a+1) ∧
    (a+b)*(a+b+1)*W ((1-X)*X)=a*b ∧
    (a+b)*(a+b+1)*(a+b+2)*W ((1-X)*(X*X))=a*(a+1)*b := by
  obtain ⟨y,x⟩ := h.first pw
  have z := h.x.mean
  have t := h.x.y.mean
  simp only [tilt_app,mul_one] at z t
  have p : (a+b)*(a+b+1)*W (X*X)=a*(a+1) := by
    linear_combination (a+b)*z+(a+1)*x
  have q : (a+b)*(a+b+1)*W ((1-X)*X)=a*b := by
    rw [sub_mul,one_mul,map_sub]
    linear_combination (a+b+1)*x-p
  refine ⟨p,q,?_⟩
  rw [show (X:ℝ[X])*((1-X)*X)=(1-X)*(X*X) by ring,mul_comm X (1-X)] at t
  linear_combination (a+b)*(a+b+1)*t+(a+1)*q

theorem linear_result (ha : 0<a) (h : good W a b) (pw : W 1=1) (hb : 0<b)
    (f : ℝ[X]) (d : f.natDegree ≤ 1) (pos : 0 < W f)
    (mean : (1+a+b)*W (X*f)=(1+a)*W f) :
    ∃ c : ℝ, 0<c ∧ f=C c*X := by
  have df : f=C (f.coeff 0)+C (f.coeff 1)*X := by
    simpa [sum_range_succ] using (f.as_sum_range_C_mul_X_pow' (show f.natDegree < 2 by omega))
  have s := h.bias f 1
  have eq : (1-X)*(X*derivative f-C 1*f) = -(C (f.coeff 0)*(1-X)) := by
    conv_lhs => rw [df]
    simp [derivative_mul];ring
  rw [eq,map_neg,cmul] at s
  have z : f.coeff 0=0 := by
    have r : 0 < W (1-X) := by
      have r := (h.first pw).1
      apply pos_of_mul_pos_right _ (by positivity : 0 ≤ a+b)
      rwa [r]
    exact (mul_eq_zero.mp (show f.coeff 0*W (1-X)=0 by linarith only [s,mean])).resolve_right r.ne'
  rw [z,map_zero,zero_add] at df
  refine ⟨f.coeff 1,?_,df⟩
  rw [df,cmul] at pos
  apply pos_of_mul_pos_left pos
  exact nonneg_of_mul_nonneg_right ((h.first pw).2.symm ▸ ha.le) (by positivity : 0 < a+b)
end
end JF
namespace JF
noncomputable section
variable {a b : ℝ} {W : Func}

theorem fit {s A B D T z u v t r j k : ℝ}
    (hb : 0<b) (eq : s=a+b)
    (x : s*t=a) (y : s*r=b) (x2 : s*(s+1)*j=a*(a+1))
    (xy : s*(s+1)*k=a*b)
    (av : z=A+B*t+D*j)
    (q1 : -(2*A*r+B*k)=(s+2)*u-(a+2)*z)
    (one : (s+2)*u=(a+2)*z)
    (two : (s+2)*(s+3)*v=((a+2)*(a+3)+2*b*T)*z)
    (q2 : ∃ l : ℝ, s*(s+1)*(s+2)*l=a*(a+1)*b ∧
       -(2*A*k+B*l)=(s+3)*v-(a+3)*u) :
    a*B = -2*(s+1)*A ∧
    (b+1)*A = s*(s+1)*T*z ∧
    a*(a+1)*D = s*(s+1)*z+(s+1)*(s+2)*A := by
  have p : a*B = -2*(s+1)*A := by
    apply mul_left_cancel₀ hb.ne'
    linear_combination -s*(s+1)*q1 -s*(s+1)*one -2*A*(s+1)*y-B*xy
  refine ⟨p,?_,?_⟩
  · obtain ⟨l,v2,e⟩ := q2
    apply mul_left_cancel₀ (show 2*b ≠ 0 by positivity)
    linear_combination s*(s+1)*(s+2)*e+2*A*(s+2)*xy+B*v2+s*(s+1)*two-
      s*(s+1)*(a+3)*one+b*(a+1)*p-2*b*A*eq
  linear_combination -s*(s+1)*av-B*(s+1)*x-D*x2-(s+1)*p

theorem solve (ha : 0<a) (hb : 0<b) (h : good W a b) (pw : W 1=1)
    (f : ℝ[X]) (d : f.natDegree ≤ 2) (pos : 0 < W f)
    (T : ℝ) (one : (2+a+b)*W (X*f)=(2+a)*W f)
    (two : (2+a+b)*(2+a+b+1)*W (X*(X*f))=((2+a)*(2+a+1)+b*T*2*(2-1))*W f) :
    ∃ c : ℝ, 0<c ∧ ∀ x : ℝ, f.eval x =
      c*((b+1)*x^2+T*((a+b+1)*(a+b+2)*x^2-2*(a+1)*(a+b+1)*x+a*(a+1))) := by
  let A := f.coeff 0
  let B := f.coeff 1
  let D := f.coeff 2
  have df : f=C A+C B*X+C D*(X*X) := by
    simpa [sum_range_succ,A,B,D,sq] using (f.as_sum_range_C_mul_X_pow' (show f.natDegree < 3 by omega))
  have av : W f=A+B*W X+D*W (X*X) := by
    rw [df,map_add,map_add,cmul,cmul,←mul_one (C A),cmul,pw,mul_one]
  have p := h.bias f 2
  have q := h.x.bias f 2
  have eq : (1-X)*(X*derivative f-C 2*f)=-(C (2*A)*(1-X)+C B*((1-X)*X)) := by
    rw [df]
    simp [derivative_mul,show (C (2:ℝ):ℝ[X])=2 by rw [show (2:ℝ)=1+1 by norm_num,map_add,map_one];norm_num];ring
  rw [eq,map_neg,map_add,cmul,cmul] at p
  simp only [tilt_app,eq] at q
  rw [show X*(-(C (2*A)*(1-X)+C B*((1-X)*X))) =
    -(C (2*A)*((1-X)*X)+C B*((1-X)*(X*X))) by ring,map_neg,map_add,cmul,cmul] at q
  obtain ⟨x2,xy,y2⟩ := h.second pw
  obtain ⟨k1,k2,k3⟩ := fit (T:=T) (u:=W (X*f)) (v:=W (X*(X*f))) hb rfl (h.first pw).2
    (h.first pw).1 x2 xy av p (by linarith only [one]) (by linarith only [two])
    ⟨_,y2,by linarith only [q]⟩
  let c := (a+b)*(a+b+1)*W f/(a*(a+1)*(b+1))
  have e : c*(a*(a+1)*(b+1))=(a+b)*(a+b+1)*W f :=
    div_mul_cancel₀ _ (by positivity)
  have eA : A=c*T*a*(a+1) := by
    apply mul_left_cancel₀ (show b+1 ≠ 0 by positivity)
    linear_combination k2-T*e
  have eB : B= -2*c*T*(a+1)*(a+b+1) := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination k1-2*(a+b+1)*eA
  have eD : D=c*((b+1)+T*(a+b+1)*(a+b+2)) := by
    apply mul_left_cancel₀ (show a*(a+1) ≠ 0 by positivity)
    linear_combination k3-e+(a+b+1)*(a+b+2)*eA
  refine ⟨c,by unfold c;positivity,fun x => ?_⟩
  rw [df,eA,eB,eD]
  simp
  ring

end
end JF
open Polynomial

theorem jacobi_fisher_last_three_formulas (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (p : ℕ) (hp : 2 ≤ p) :
    let m := ((p/2:ℕ):ℝ)
    let e := ((p%2:ℕ):ℝ)
    let T := (2*m*(m+a+e-1))/(((p:ℝ)+a+b-1)*p*(p-1))
    (∃ c : ℝ, 0<c ∧ ∀ x : ℝ, (jacobi_fisher_iterate a b p (p-2)).eval x =
      c*((b+1)*x^2+T*((a+b+1)*(a+b+2)*x^2-2*(a+1)*(a+b+1)*x+a*(a+1)))) ∧
    (∃ r : ℝ, 0<r ∧ jacobi_fisher_iterate a b p (p-1)=Polynomial.C r*Polynomial.X ∧ jacobi_fisher_iterate a b p p=Polynomial.C (a*r)) := by
  intro m e T
  obtain ⟨W,pw,w⟩ := JF.exists_weight ha hb
  have h := JF.iterate a b ha hb w (pw.symm ▸ one_pos) p hp
  have dp (k : ℕ) (hk : k ≤ p) : (p:ℝ)-↑(p-k:ℕ)=k := by rw [Nat.cast_sub hk];ring
  constructor
  · have g := h (p-2) (by omega)
    dsimp only at g
    rw [show p-(p-2)=2 by omega,dp 2 hp,Nat.cast_ofNat] at g
    exact JF.solve ha hb w pw _ g.1 g.2.1 T g.2.2.1 g.2.2.2
  have g := h (p-1) (by omega)
  dsimp only at g
  rw [show p-(p-1)=1 by omega,dp 1 (by omega),Nat.cast_one] at g
  obtain ⟨r,pr,er⟩ := JF.linear_result ha w pw hb _ g.1 g.2.1 g.2.2.1
  refine ⟨r,pr,er,?_⟩
  conv_lhs =>
    arg 4
    rw [show p=p-1+1 by omega]
  rw [jacobi_fisher_iterate,er,dp 1 (by omega)]
  simp [derivative_mul]
  ring
