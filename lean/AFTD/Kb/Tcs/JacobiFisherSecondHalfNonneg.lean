import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg
import AFTD.Kb.Tcs.JacobiFisherFirstIterateIffCubic
import AFTD.Kb.Tcs.JacobiFisherOuterIteratesIffCubic
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# jacobi_fisher_second_half_nonneg

Topic: combinatorics   Node: 53fabf9a5b05

Provenance: original. Related work: OP-3727, the two-parameter question proposed here for the angular tests motivated by arXiv:2612.17520, Section 4. Use the Jacobi equation and its derivative to obtain a quadratic form in the initial Jacobi factor and its derivative. Bound its determinant in the central interval by grouping the last four homogeneous coefficients. Near one, separate the product with the second homogeneous derivative in the complementary variable, control it by two lowered Jacobi equations, and check the remaining quadratic by coefficient positivity.

For all real a,b with 1/2 ≤ a ≤ b, every natural order p ≥ 2 and every x in [0,1], the second Jacobi–Fisher iterate F₂(x) is nonnegative. Write p=2m+e, e=0 or 1. The initial polynomial is x^e times the square of the shifted Jacobi polynomial with parameters b,a−1+e and degree m. With q=p−k the next iterate is x(1−x)Fₖ″+[a−(a+b)x]Fₖ′+q(q+a+b−1)Fₖ.
-/

open Polynomial JacobiFirstIterate
namespace JFSecond
noncomputable section
set_option maxHeartbeats 1600000
variable {a b x : ℝ} {n : ℕ} {f : ℝ[X]}

theorem near (h : JF.Mode a b n f) (ha : 0<a) (hb : 0<b) (hx : x ≤ 1)
    (hy : (n:ℝ)*(n+a+b-1)*(1-x) ≤ b) :
    ∃ u : ℝ, 0 ≤ u ∧ f.eval x = f.eval 1 * u := by
  have e := reflected_ode f a b ((n:ℝ)*(n+a+b-1)) h.eq
  rw [show (n:ℝ)+a+b-1=n+b+a-1 by ring] at e hy
  have hk : (n:ℝ)*(n+b+a-1)/b*(1-x) ≤ 1 := by
    rwa [div_mul_eq_mul_div,div_le_one hb]
  obtain ⟨u,w,h1,_,h3,_,_⟩ := edge_bounds _ n b a hb ha e (1-x) (by linarith) hk
  refine ⟨u,by linarith,?_⟩
  simpa [coeff_zero_eq_eval_zero,eval_comp] using h1

theorem lower_at_one (h : JF.Mode a b n f) :
    b * (JF.R n f).eval 1 = -(n:ℝ)*(n+a-1)*f.eval 1 := by
  have s := congrArg (fun k => k.eval 1) h.eq
  simp [JF.Q,JF.L,JF.σ,JF.τ] at s
  simp [JF.R]
  linear_combination s

theorem near_pair (h : JF.Mode a b n f) (hn : 3 ≤ n) (ha : 0<a) (hb : 0<b)
    (hx : x ≤ 1) (hy : (n:ℝ)*(n+a+b-1)*(1-x) ≤ b) :
    0 ≤ f.eval x * (JF.R (n-1) (JF.R n f)).eval x := by
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, n=j+1+1 := ⟨n-2,by omega⟩
  have e := h.down
  have d := e.down
  have hj : (1:ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hy' : (j:ℝ)*(j+a+(b+1+1)-1)*(1-x) ≤ b+1+1 := by
    push_cast at hy
    nlinarith [mul_nonneg (show 0≤(j:ℝ)+a+b+1 by linarith) (sub_nonneg.mpr hx)]
  obtain ⟨u,pu,hu⟩ := near h ha hb hx hy
  obtain ⟨v,pv,hv⟩ := near d ha (by linarith) hx hy'
  have t := lower_at_one h
  have s := lower_at_one e
  push_cast at t s hv ⊢
  rw [hu,show (j:ℝ)+1+1-1=j+1 by ring,hv]
  apply nonneg_of_mul_nonneg_right _ (show 0 < b*(b+1) by positivity)
  set g := JF.R ((j:ℝ)+1+1) f
  set l := JF.R ((j:ℝ)+1) g
  have r : l.eval 1 * (b*(b+1)) =
      ((j:ℝ)+1)*(j+1+a-1)*(j+1+1)*(j+1+1+a-1)*f.eval 1 := by
    linear_combination b*s - ((j:ℝ)+1)*(j+1+a-1)*t
  rw [show b*(b+1)*(f.eval 1*u*(l.eval 1*v)) =
      f.eval 1*u*v*(l.eval 1*(b*(b+1))) by ring, r]
  have l1 : 0 < (j:ℝ)+1+a-1 := by linarith
  have l2 : 0 < (j:ℝ)+1+1+a-1 := by linarith
  rw [show f.eval 1*u*v*(((j:ℝ)+1)*(j+1+a-1)*(j+1+1)*(j+1+1+a-1)*f.eval 1) =
    (f.eval 1)^2*u*v*((j:ℝ)+1)*(j+1+a-1)*(j+1+1)*(j+1+1+a-1) by ring]
  positivity
end
end JFSecond
namespace JFSecond
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 4800

def quad (A B C P D : ℝ) := A*P^2+2*B*P*D+C*D^2

theorem qpos {A B C : ℝ} (pa : 0<A) (det : 0≤A*C-B^2) (P D : ℝ) :
    0 ≤ quad A B C P D := by
  apply nonneg_of_mul_nonneg_right _ pa
  unfold quad
  linarith only [sq_nonneg (A*P+B*D),mul_nonneg det (sq_nonneg D)]

theorem tail {x y b H M d₁ d₂ : ℝ} (px : 0≤x) (py : 0≤y)
    (pb : 0<b) (pH : 0≤H) (pr : 0<M-b) (h : b*x≤(M-b)*y)
    (hd : 0≤d₁) (hc : 0≤ b*d₁+(M-b)*(d₂-(2*H+(M-b))*(M-b))) :
    0 ≤ d₁*y^3 + d₂*x*y^2 - 2*b*H*x^2*y - b^2*x^3 := by
  let r := M-b
  have l : 0 ≤ d₁*y+(d₂-(2*H+r)*r)*x := by
    apply nonneg_of_mul_nonneg_right _ pr
    unfold r
    linarith only [mul_nonneg hd (sub_nonneg.mpr h),mul_nonneg hc px]
  have w : 0 ≤ ((2*H+r)*y+b*x) := by unfold r; positivity
  have g := mul_nonneg (mul_nonneg px (sub_nonneg.mpr h)) w
  unfold r at g l
  linarith only [g,mul_nonneg l (sq_nonneg y)]

theorem central (b U V W L N I J M H : ℝ)
    (pI : 0≤I) (pL : 0≤I*L)
    (pU : 0< (b+1)*U-2*M*(M-(b+1))) (pH : 0≤H) (pM : 0<M-(b+1)) (pb : 0<b+1)
    (h3 : -2*M*J+2*W*(b+1) = -2*(b+1)*H)
    (h0 : 0 ≤ U*L-V^2+I*N)
    (h1 : 0 ≤ U*N-2*M*L+2*V*W+I*J)
    (h2 : 0 ≤ (b+1)*(U*N-2*M*L+2*V*W+I*J)+(M-(b+1))*
      (U*J-2*M*N-W^2-2*V*(b+1)-(2*H+(M-(b+1)))*(M-(b+1))))
    (x y z : ℝ) (px : 0<x) (py : 0<y) (pz : 0<z)
    (hz : I*x=I*z) (h : (b+1)*x≤(M-(b+1))*y) (P D : ℝ) :
    0 ≤ quad (I*y^2+z*(U*y-2*M*x)) (z*(V*y^2-W*x*y+(b+1)*x^2))
      (z*(L*y^3+N*x*y^2+J*x^2*y)) P D := by
  have T := tail px.le py.le pb pH pM h h1 h2
  apply qpos
  · have g : 0<U*y-2*M*x := by
      apply pos_of_mul_pos_right _ pb.le
      have pm : 0<M := by linarith
      linarith only [mul_pos pU py,mul_le_mul_of_nonneg_left h pm.le]
    positivity
  have i : I*z*x=I*z^2 := by linear_combination z*hz
  have i' : I*z*x^2=I*z^2*x := by linear_combination z*x*hz
  have c := add_nonneg (mul_nonneg pL (show 0≤z*y^5 by positivity))
    (add_nonneg (mul_nonneg h0 (show 0≤z^2*y^4 by positivity))
      (mul_nonneg T (show 0≤z^2*x by positivity)))
  apply c.trans
  apply le_of_eq
  linear_combination -N*y^4*i-J*y^3*i'-z^2*x^3*y*h3

end
end JFSecond
namespace JFSecond
noncomputable section
set_option maxHeartbeats 3000000

theorem regular (U V W L N I J : ℝ)
    (pI : 0≤I) (pL : 0≤I*L) (pU : 0<U)
    (h0 : 0 ≤ U*L-V^2+I*N)
    (h1 : 0 ≤ U*N+2*V*W+I*J)
    (h2 : 0 ≤ U*J-W^2)
    (x y z : ℝ) (px : 0<x) (py : 0<y) (pz : 0<z)
    (hz : I*x=I*z) (P D : ℝ) :
    0 ≤ quad (I*y+z*U) (z*(V*y-W*x)) (z*(L*y^2+N*x*y+J*x^2)) P D := by
  apply qpos (by positivity)
  have i : I*z*x=I*z^2 := by linear_combination z*hz
  have i' : I*z*x^2=I*z^2*x := by linear_combination z*x*hz
  have c := add_nonneg (mul_nonneg pL (show 0≤z*y^3 by positivity))
    (add_nonneg (mul_nonneg h0 (show 0≤z^2*y^2 by positivity))
      (add_nonneg (mul_nonneg h1 (show 0≤z^2*x*y by positivity))
        (mul_nonneg h2 (show 0≤z^2*x^2 by positivity))))
  apply c.trans
  apply le_of_eq
  linear_combination -N*y^2*i-J*y*i'

def rem (m a b e x y P D : ℝ) :=
  (m*(m-1)*y-m*(m+a+b+e)*x)*P+x*((b+1)*x-(2*(m-1)+a+e)*y)*D

theorem rem_eval (m : ℕ) (hm : 3≤ m) (a b e x : ℝ) (ha : 0<a+e) (hb : 0<b+1)
    (hx : x≤1) (hy : (m:ℝ)*(m+a+b+e)*(1-x) ≤ b+1) (f : ℝ[X])
    (h : JF.Mode (a+e) (b+1) m f) :
    0 ≤ f.eval x * rem m a b e x (1-x) (f.eval x) ((derivative f).eval x) := by
  have hh := near_pair h hm ha hb hx (by
    rwa [show (m:ℝ)+(a+e)+(b+1)-1=m+a+b+e by ring])
  have j := congrArg (fun k => k.eval x) h.eq
  simp [JF.Q,JF.L,JF.σ,JF.τ] at j
  apply (mul_nonneg (sub_nonneg.mpr hx) hh).trans
  apply le_of_eq
  simp [JF.R,derivative_mul,rem]
  linear_combination x*(f.eval x)*j

def form (m a b e U V W L N I J x y z P D : ℝ) :=
  y*quad (I*y+z*U) (z*(V*y-W*x)) (z*(L*y^2+N*x*y+J*x^2)) P D +
  2*z*P*rem m a b e x y P D

theorem form_expand (m a b e U V W L N I J x y z P D : ℝ) :
    form m a b e U V W L N I J x y z P D =
    quad (I*y^2+z*((U+2*m*(m-1))*y-2*(m*(m+a+b+e))*x))
      (z*(V*y^2-(W+2*(m-1)+a+e)*x*y+(b+1)*x^2))
      (z*(L*y^3+N*x*y^2+J*x^2*y)) P D := by
  unfold form rem quad
  ring
end
end JFSecond
namespace JFSecond
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 5000

def evenForm (m a b x P D : ℝ) := form m a b 0
    (m^2*(2*a^2+4*a*b+4*a*m-a+2*b^2+4*b*m-b+4*m^2-8*m+5))
    (m*(2*a-1)*(a+b+m))
    (m*(2*a*b+3*a+2*b^2+2*b*m+3*b+m+2))
    (a*(2*a-1))
    (-2*(2*a*b+3*a-b-2*m^2+4*m-3))
    (0)
    ((b+1)*(2*b+5)) x (1-x) 1 P D

theorem evenPositive (m a b x P D : ℝ) (hm : 3≤ m) (ha : 1/2≤a) (hab : a≤b)
    (hx : 0<x) (hx1 : x<1)
    (hr : m*(m+a+b+0)*(1-x)≤b+1 → 0 ≤ P * rem m a b 0 x (1-x) P D) :
    0 ≤ evenForm m a b x P D := by
  have hy : 0<1-x := by linarith
  unfold evenForm
  rcases le_total (m*(m+a+b+0)*(1-x)) (b+1) with h|h
  · unfold form
    rw [mul_assoc (2*1) P]
    apply add_nonneg _ (mul_nonneg (by positivity) (hr h))
    apply mul_nonneg hy.le
    refine regular _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ x (1-x) 1 hx hy (by positivity) (by ring) P D
    all_goals
      obtain ⟨u,hu,rfl⟩ : ∃ u, 0≤u ∧ m=u+3 := ⟨m-3,by linarith,by ring⟩
      obtain ⟨v,hv,rfl⟩ : ∃ v, 0≤v ∧ b=v+a := ⟨b-a,by linarith,by ring⟩
      obtain ⟨t,ht,rfl⟩ : ∃ t, 0≤t ∧ a=t+1/2 := ⟨a-1/2,by linarith,by ring⟩
      ring_nf
      all_goals positivity
  rw [form_expand]
  refine central b _ _ _ _ _ _ _ _ (2*a*m-a+2*b*m+4*m^2-4*m+2)
    ?_ ?_ ?_ ?_ ?_ ?_ (by ring) ?_ ?_ ?_ x (1-x) 1 hx hy (by positivity)
    (by ring) (by linarith only [h]) P D
  all_goals
    obtain ⟨u,hu,rfl⟩ : ∃ u, 0≤u ∧ m=u+3 := ⟨m-3,by linarith,by ring⟩
    obtain ⟨v,hv,rfl⟩ : ∃ v, 0≤v ∧ b=v+a := ⟨b-a,by linarith,by ring⟩
    obtain ⟨t,ht,rfl⟩ : ∃ t, 0≤t ∧ a=t+1/2 := ⟨a-1/2,by linarith,by ring⟩
    ring_nf
    all_goals positivity

def oddForm (m a b x P D : ℝ) := form m a b 1
    (m*(2*a^2*m+4*a*b*m+4*a*m^2+5*a*m-4*a+2*b^2*m+4*b*m^2+3*b*m-2*b+4*m^3-2*m))
    (m*(2*a^2+2*a*b+2*a*m+a-b+m-3))
    (2*a*b*m+3*a*m-a+2*b^2*m+2*b*m^2+5*b*m-b+m^2+3*m)
    ((a+1)*(2*a-1))
    (-2*(2*a*b+2*a-b-2*m^2+2*m-1))
    (2*a*m*(m-1))
    ((b+1)*(2*b+5)) x (1-x) x P D

theorem oddPositive (m a b x P D : ℝ) (hm : 3≤ m) (ha : 1/2≤a) (hab : a≤b)
    (hx : 0<x) (hx1 : x<1)
    (hr : m*(m+a+b+1)*(1-x)≤b+1 → 0 ≤ P * rem m a b 1 x (1-x) P D) :
    0 ≤ oddForm m a b x P D := by
  have hy : 0<1-x := by linarith
  unfold oddForm
  rcases le_total (m*(m+a+b+1)*(1-x)) (b+1) with h|h
  · unfold form
    rw [mul_assoc (2*x) P]
    apply add_nonneg _ (mul_nonneg (by positivity) (hr h))
    apply mul_nonneg hy.le
    refine regular _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ x (1-x) x hx hy (by positivity) (by ring) P D
    all_goals
      obtain ⟨u,hu,rfl⟩ : ∃ u, 0≤u ∧ m=u+3 := ⟨m-3,by linarith,by ring⟩
      obtain ⟨v,hv,rfl⟩ : ∃ v, 0≤v ∧ b=v+a := ⟨b-a,by linarith,by ring⟩
      obtain ⟨t,ht,rfl⟩ : ∃ t, 0≤t ∧ a=t+1/2 := ⟨a-1/2,by linarith,by ring⟩
      ring_nf
      all_goals positivity
  rw [form_expand]
  refine central b _ _ _ _ _ _ _ _ (2*a*m+2*b*m+b+4*m^2+1)
    ?_ ?_ ?_ ?_ ?_ ?_ (by ring) ?_ ?_ ?_ x (1-x) x hx hy (by positivity)
    (by ring) (by linarith only [h]) P D
  all_goals
    obtain ⟨u,hu,rfl⟩ : ∃ u, 0≤u ∧ m=u+3 := ⟨m-3,by linarith,by ring⟩
    obtain ⟨v,hv,rfl⟩ : ∃ v, 0≤v ∧ b=v+a := ⟨b-a,by linarith,by ring⟩
    obtain ⟨t,ht,rfl⟩ : ∃ t, 0≤t ∧ a=t+1/2 := ⟨a-1/2,by linarith,by ring⟩
    ring_nf
    all_goals positivity

end
end JFSecond
namespace JFSecond
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 3500

def first (m a e : ℝ) (f : ℝ[X]) :=
  let z := C (1-e)+C e*X
  (C (2*m*(m+e-1))*z+C (e*a))*f^2+2*X*f*derivative f+
    2*z*X*(1-X)*(derivative f)^2

def value (m a b e x P D : ℝ) :=
  let y := 1-x
  let t := x*y
  let z := 1-e+e*x
  let q := 2*m+e-1
  let w := a-(a+b)*x
  let M := m*(m+a+b+e)
  let A := 2*m*(m+e-1)*z+e*a
  let A' := 2*m*(m+e-1)*e
  let c' := 2*(e*t+z*(1-2*x))
  let c'' := 4*(e*(1-2*x)-z)
  let l := a+e-(a+b+1+e)*x
  let Z := -(l*D+M*P)
  y*(t*(4*A'*P*D+(2*A+4+c'')*D^2)+
    Z*((2*A+4)*P+(6*x+4*c')*D)+4*z*Z^2+
    w*(A'*P^2+2*(A+1)*P*D+(2*x+c')*D^2)+
    q*(q+a+b-1)*(A*P^2+2*x*P*D+2*z*t*D^2))+
    (2*P+4*z*y*D)*((w-(l+1-2*x))*Z-t*(M-a-b-1-e)*D)

theorem jet_aux (x y P D J K z q w A A' c' c'' l Z B N : ℝ)
    (j : x*y*J=Z)
    (k : x*y*K+(l+1-2*x)*J+N*D=0) :
    y*(x*y*(4*A'*P*D+(2*A+4+c'')*D^2+
      ((2*A+4)*P+(6*x+4*c')*D)*J+4*z*x*y*J^2+
      x*(2*P+4*z*y*D)*K)+
      w*(A'*P^2+2*(A+1)*P*D+(2*x+c')*D^2+x*(2*P+4*z*y*D)*J)+q*B) =
    y*(x*y*(4*A'*P*D+(2*A+4+c'')*D^2)+
      Z*((2*A+4)*P+(6*x+4*c')*D)+4*z*Z^2+
      w*(A'*P^2+2*(A+1)*P*D+(2*x+c')*D^2)+q*B)+
      (2*P+4*z*y*D)*((w-(l+1-2*x))*Z-x*y*N*D) := by
  rw [←j]
  linear_combination x*y*(2*P+4*z*y*D)*k

theorem jet (m a b e x : ℝ) (f : ℝ[X])
    (h : JF.Q (a+e) (b+1) m f=0) :
    (1-x)*(JF.Q a b (2*m+e-1) (first m a e f)).eval x =
      value m a b e x (f.eval x) ((derivative f).eval x) := by
  let P := f.eval x
  let D := (derivative f).eval x
  let J := (derivative (derivative f)).eval x
  let K := (derivative (derivative (derivative f))).eval x
  let z := 1-e+e*x
  let A := 2*m*(m+e-1)*z+e*a
  let A' := 2*m*(m+e-1)*e
  let c' := 2*(e*(x*(1-x))+z*(1-2*x))
  let c'' := 4*(e*(1-2*x)-z)
  let l := a+e-(a+b+1+e)*x
  let M := m*(m+a+b+e)
  let Z := -(l*D+M*P)
  let N := M-a-b-1-e
  have j : x*(1-x)*J = Z := by
    have g := congrArg (fun k => k.eval x) h
    simp [JF.Q,JF.L,JF.σ,JF.τ] at g
    unfold Z l M P D J
    linear_combination g
  have k : x*(1-x)*K+(l+1-2*x)*J+N*D=0 := by
    have g := congrArg (fun k => (derivative k).eval x) h
    simp [JF.Q,JF.L,JF.σ,JF.τ,derivative_mul] at g
    unfold K l J N M D
    linear_combination g
  have v := jet_aux x (1-x) P D J K z ((2*m+e-1)*(2*m+e-1+a+b-1)) (a-(a+b)*x)
    A A' c' c'' l Z (A*P^2+2*x*P*D+2*z*(x*(1-x))*D^2) N j k
  apply Eq.trans _ v
  simp [JF.Q,JF.L,JF.σ,JF.τ,first,derivative_pow,derivative_mul]
  unfold A A' c' c'' z P D J K
  ring <;> simp

theorem even_value (m a b x P D : ℝ) :
    value m a b 0 x P D = 2*evenForm m a b x P D := by
  unfold value evenForm form quad rem
  ring

theorem odd_value (m a b x P D : ℝ) :
    value m a b 1 x P D = 2*oddForm m a b x P D := by
  unfold value oddForm form quad rem
  ring
end
end JFSecond
namespace JFSecond
noncomputable section
set_option maxHeartbeats 1500000

theorem first_even (m : ℕ) (a b : ℝ) :
    jacobi_fisher_iterate a b (2*m) 1 =
    first m a 0 (shifted_jacobi_polynomial m b (a-1+0)) := by
  apply Polynomial.funext
  intro x
  rw [even_formula]
  simp [first]
  ring

theorem first_odd (m : ℕ) (a b : ℝ) :
    jacobi_fisher_iterate a b (2*m+1) 1 =
    first m a 1 (shifted_jacobi_polynomial m b (a-1+1)) := by
  apply Polynomial.funext
  intro x
  rw [odd_formula]
  simp [first]
  ring

theorem start (m : ℕ) (a b e : ℝ) :
    JF.Mode (a+e) (b+1) m (shifted_jacobi_polynomial m b (a-1+e)) := by
  rw [show a-1+e=a+e-1 by ring]
  exact JF.mode0 (a+e) b m

theorem step (a b : ℝ) (p : ℕ) :
    jacobi_fisher_iterate a b p 2 =
      JF.Q a b ((p:ℝ)-1) (jacobi_fisher_iterate a b p 1) := by
  rw [jacobi_fisher_iterate,Nat.cast_one]
  rfl

end
end JFSecond

open JFSecond in
theorem jacobi_fisher_second_half_nonneg (a b : ℝ) (ha : 1/2 ≤ a) (hab : a ≤ b)
    (p : ℕ) (hp : 2 ≤ p) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ (jacobi_fisher_iterate a b p 2).eval x := by
  have pa : 0<a := by linarith
  have pb : 0<b := by linarith
  by_cases hs : p≤5
  · have hc : 0 ≤ 2*a^2+2*a*b+4*a-b-1 := by
      nlinarith [mul_nonneg (show 0≤2*a-1 by linarith) pb.le]
    exact (jacobi_fisher_outer_iterates_iff_cubic a b pa hab).mpr hc p hp 2 hp (by omega) x hx
  have he := jacobi_fisher_endpoints_nonneg a b pa pb p hp 2 hp
  rcases hx.1.eq_or_lt with u|h
  · rw [←u]; exact he.1
  rcases hx.2.eq_or_lt with u|r
  · rw [u]; exact he.2
  apply nonneg_of_mul_nonneg_right _ (show 0<1-x by linarith)
  rw [step]
  obtain ⟨m,hm,ep⟩ : ∃ m : ℕ, 3 ≤ m ∧ (p=2*m ∨ p=2*m+1) := ⟨p/2,by omega,by omega⟩
  have hmr : (3:ℝ) ≤ m := by exact_mod_cast hm
  rcases ep with ep|ep
  · rw [ep,first_even]
    push_cast
    have hh := start m a b 0
    rw [show 2*(m:ℝ)-1=2*m+0-1 by ring,jet _ _ _ _ _ _ hh.eq, even_value]
    apply mul_nonneg (by norm_num)
    exact evenPositive _ _ _ _ _ _ hmr ha hab h r
      (fun e => rem_eval _ hm _ _ _ _ (by linarith) (by linarith) r.le e _ hh)
  rw [ep,first_odd]
  push_cast
  have hh := start m a b 1
  rw [jet _ _ _ _ _ _ hh.eq,odd_value]
  apply mul_nonneg (by norm_num)
  exact oddPositive _ _ _ _ _ _ hmr ha hab h r
    (fun e => rem_eval _ hm _ _ _ _ (by linarith) (by linarith) r.le e _ hh)
