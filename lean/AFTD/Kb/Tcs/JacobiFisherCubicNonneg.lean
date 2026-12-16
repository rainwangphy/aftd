import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherLastCubicFormula
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.F

/-!
# jacobi_fisher_cubic_nonneg

Topic: combinatorics   Node: 230cfefc80c6

Provenance: original. Related work: OP-3727, the proposed two-parameter generalization of the angular tests motivated by arXiv:2612.17520, Section 4. With y=1−x, split off a positive multiple of y(y−(b+2)x/(a+1))². What remains is x times a quadratic. From its discriminant gap after clearing positive factors, subtract the cubic test times a nonnegative multiplier. The remainder expands with nonnegative coefficients in m−2, a−1/4 and b−a.

Let 0<a≤b and 2a²+2ab+4a−b−1≥0. For every order p≥4 the iterate at k=p−3 is nonnegative on [0,1]. At order p=2m+e, e=0 or 1, the initial polynomial is x^e times the square of P_m^(b,a−1+e)(2x−1). At step k, q=p−k, apply x(1−x) times the second derivative, plus [a−(a+b)x] times the first derivative, plus q(q+a+b−1) times the polynomial.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 4300
noncomputable section
namespace JFCubic

def gap (a b P Q N D : ℝ) :=
  4*(P*D+b*Q*(3*D-N))*(3*(a+1)*D-(a+3)*N)*(a+1)^2*(b+1)-
    Q*(a+2)*(3*(N-2*D)*(a+1)*(b+1)-N*a*(b+2))^2

theorem even (m a b : ℝ) (hm : 2 ≤ m) (ha : 1/4 ≤ a) (hb : a≤b)
    (hc : 0 ≤ 2*a^2+2*a*b+4*a-b-1) :
    0 ≤ gap a b ((2*m-1)*(2*m+a+b-1)) (a+m-1) (3*(m+a-2)) (2*(2*m+a+b-2)) := by
  have hp := mul_nonneg (show 0 ≤ 48*(a+1)^2*(m-2)*b^3 by
      have : 0 ≤ b := by linarith
      have : 0 ≤ m-2 := by linarith
      positivity) hc
  apply hp.trans
  rw [←sub_nonneg]
  obtain ⟨t,ht,rfl⟩ : ∃ t, 0≤t ∧ m=t+2 := ⟨m-2,by linarith,by ring⟩
  obtain ⟨u,hu,rfl⟩ : ∃ u, 0≤u ∧ b=u+a := ⟨b-a,by linarith,by ring⟩
  obtain ⟨v,hv,rfl⟩ : ∃ v, 0≤v ∧ a=v+1/4 := ⟨a-1/4,by linarith,by ring⟩
  unfold gap
  ring_nf
  positivity

theorem odd (m a b : ℝ) (hm : 2 ≤ m) (ha : 1/4 ≤ a) (hb : a≤b)
    (hc : 0 ≤ 2*a^2+2*a*b+4*a-b-1) :
    0 ≤ gap a b ((2*m+1)*(2*m+a+b)) (a+m) (3*(m-1)*(m+a-1)) ((2*m-1)*(2*m+a+b-1)) := by
  have hp := mul_nonneg (show 0 ≤ 12*(a+1)^2*(m-1)*(2*m-1)^2*b^3 by
      have : 0 ≤ b := by linarith
      have : 0 ≤ m-1 := by linarith
      positivity) hc
  apply hp.trans
  rw [←sub_nonneg]
  obtain ⟨t,ht,rfl⟩ : ∃ t, 0≤t ∧ m=t+2 := ⟨m-2,by linarith,by ring⟩
  obtain ⟨u,hu,rfl⟩ : ∃ u, 0≤u ∧ b=u+a := ⟨b-a,by linarith,by ring⟩
  obtain ⟨v,hv,rfl⟩ : ∃ v, 0≤v ∧ a=v+1/4 := ⟨a-1/4,by linarith,by ring⟩
  unfold gap
  ring_nf
  positivity

theorem norm_gap (a b P Q N D : ℝ) (ha : 0<a) (hb : 0<b) (pQ : 0<Q) (pD : 0<D)
    (cert : 0 ≤ gap a b P Q N D) :
    let R := P/Q
    let H := N/D
    let A := (R+b*(3-H))/(a*(a+1)*(a+2))
    let B := 3*(H-2)/(a*(a+1))
    let F := 3*(1-H)/(a*(b+1))
    let E := H/((b+1)*(b+2))
    let r := (b+2)/(a+1)
    (B-r^2*E)^2 ≤ 4*A*(F+2*r*E) := by
  intro R H A B F E r
  have p : 0 < Q*D^2*a^2*(a+1)^4*(a+2)*(b+1)^2 := by positivity
  rw [←sub_nonneg]
  apply nonneg_of_mul_nonneg_right _ p
  apply le_trans cert
  apply le_of_eq
  unfold gap A B F E r R H
  field_simp
  <;> ring

theorem nonneg {a b P Q N D : ℝ} (ha : 0<a) (hb : 0<b)
    (pP : 0<P) (pQ : 0<Q) (pD : 0<D) (pN : 0≤N) (sN : N≤D)
    (cert : 0 ≤ gap a b P Q N D) (x y : ℝ) (px : 0≤x) (py : 0≤y) :
    let R := Q/P
    let H := N/D
    0 ≤ (1+3*b*R-b*R*H)/(a*(a+1)*(a+2))*x^3+3*(b*R*H-2*b*R)/(a*(a+1)*b)*x^2*y+
        3*(b*R-b*R*H)/(a*b*(b+1))*x*y^2+b*R*H/(b*(b+1)*(b+2))*y^3 := by
  intro R H
  let A := (P/Q+b*(3-H))/(a*(a+1)*(a+2))
  let B := 3*(H-2)/(a*(a+1))
  let F := 3*(1-H)/(a*(b+1))
  let E := H/((b+1)*(b+2))
  let r := (b+2)/(a+1)
  have ph : 0 ≤ H := by unfold H;positivity
  have sh : H ≤ 1 := (div_le_one pD).mpr sN
  have app : 0<A := by
    have t : 0 < 3-H := by linarith
    unfold A;positivity
  have ep : 0≤E := by unfold E;positivity
  have discr : (B-r^2*E)^2 ≤ 4*A*(F+2*r*E) := norm_gap a b P Q N D ha hb pQ pD cert
  have sign : 0 ≤ A*x^2+(B-r^2*E)*x*y+(F+2*r*E)*y^2 := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*A by positivity)
    linarith only [sq_nonneg (2*A*x+(B-r^2*E)*y),mul_le_mul_of_nonneg_right discr (sq_nonneg y)]
  have form := mul_nonneg (show 0≤R by unfold R;positivity)
    (add_nonneg (mul_nonneg px sign) (mul_nonneg (mul_nonneg py ep) (sq_nonneg (y-r*x))))
  apply form.trans
  apply le_of_eq
  have eq : R*(P/Q)=1 := by unfold R;field_simp
  rw [show R*(x*(A*x^2+(B-r^2*E)*x*y+(F+2*r*E)*y^2)+y*E*(y-r*x)^2) =
     (R*A)*x^3+(R*B)*x^2*y+(R*F)*x*y^2+(R*E)*y^3 by ring]
  unfold A B F E
  rw [←mul_div_assoc,mul_add,eq]
  field_simp
  <;> ring
end JFCubic
end

theorem jacobi_fisher_cubic_nonneg (a b : ℝ) (ha : 0<a) (hab : a ≤ b)
    (hc : 0 ≤ 2*a^2+2*a*b+4*a-b-1) (p : ℕ) (hp : 4 ≤ p) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ (jacobi_fisher_iterate a b p (p-3)).eval x := by
  have hb := ha.trans_le hab
  have low : 1/4 ≤ a := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ 1-2*a by linarith) (sub_nonneg.mpr hab)]
  obtain ⟨c,pc,f⟩ := jacobi_fisher_last_cubic_formula a b ha hb p hp
  rw [f]
  apply mul_nonneg pc.le
  let m := ((p/2:ℕ):ℝ)
  have hm : 2 ≤ m := by unfold m;exact_mod_cast (by omega : 2 ≤ p/2)
  have mp : 0 < m := by linarith
  have pe : 0 ≤ 1-x := sub_nonneg.mpr hx.2
  change 0 ≤ (1+3*b*JF.rone a b p-b*JF.rone a b p*JF.rtwo a b p)/(a*(a+1)*(a+2))*x^3+
      3*(b*JF.rone a b p*JF.rtwo a b p-2*b*JF.rone a b p)/(a*(a+1)*b)*x^2*(1-x)+
      3*(b*JF.rone a b p-b*JF.rone a b p*JF.rtwo a b p)/(a*b*(b+1))*x*(1-x)^2+
      b*JF.rone a b p*JF.rtwo a b p/(b*(b+1)*(b+2))*(1-x)^3
  rcases (show p%2=0 ∨ p%2=1 by omega) with r|r
  · have u : (p:ℝ)=2*m := by unfold m;exact_mod_cast (by omega : p=2*(p/2))
    have e : JF.rone a b p=(a+m-1)/((2*m-1)*(2*m+a+b-1)) := by
      unfold JF.rone
      rw [r,Nat.cast_zero,u]
      change 2*m*(m+a+0-1)/_ = _
      rw [mul_comm (2*m+a+b-1) (2*m),mul_assoc (2*m),mul_div_mul_left _ _ (by positivity : 2*m≠0)]
      ring_nf
    have l : JF.rtwo a b p=3*(m+a-2)/(2*(2*m+a+b-2)) := by
      unfold JF.rtwo
      rw [r,Nat.cast_zero,u,show 2*m-2=2*(m-1) by ring]
      change 3*(m-1)*(m+a+0-2)/_ = _
      have s : 0 < m-1 := by linarith
      have t : 0 < 2*m+a+b-2 := by linarith
      field_simp
      <;> ring
    rw [e,l]
    exact JFCubic.nonneg ha hb (mul_pos (by linarith) (by linarith)) (by linarith)
      (by linarith) (by linarith) (by linarith) (JFCubic.even m a b hm low hab hc) _ _ hx.1 pe
  have u : (p:ℝ)=2*m+1 := by unfold m;exact_mod_cast (by omega : p=2*(p/2)+1)
  have e : JF.rone a b p=(a+m)/((2*m+1)*(2*m+a+b)) := by
    unfold JF.rone
    rw [r,Nat.cast_one,u]
    change 2*m*(m+a+1-1)/_ = _
    rw [show 2*m+1-1=2*m by ring,show 2*m+1+a+b-1=2*m+a+b by ring]
    field_simp
    <;> ring
  have l : JF.rtwo a b p=3*(m-1)*(m+a-1)/((2*m-1)*(2*m+a+b-1)) := by
    unfold JF.rtwo
    rw [r,Nat.cast_one,u]
    change 3*(m-1)*(m+a+1-2)/_ = _
    ring_nf
  rw [e,l]
  have t : (m-1)*(m+a-1) ≤ m*(m+a-1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have b' : m*a ≤ m*b := mul_le_mul_of_nonneg_left hab mp.le
  refine JFCubic.nonneg ha hb (by positivity) (by positivity)
    (mul_pos (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith)) ?_
    (JFCubic.odd m a b hm low hab hc) _ _ hx.1 pe
  nlinarith [mul_nonneg mp.le ha.le,mul_nonneg mp.le hb.le]
