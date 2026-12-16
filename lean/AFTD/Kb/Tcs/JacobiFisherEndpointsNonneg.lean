import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.JacobiFisherFirstIterateIffCubic
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# jacobi_fisher_endpoints_nonneg

Topic: combinatorics   Node: e48b3c06ca49

Provenance: original. Related work: OP-3727, the proposed two-parameter generalization of the angular tests motivated by arXiv:2612.17520, Section 4. Commute the homogeneous derivative in one variable through every lowering. It raises the matching weight and ends by extracting the endpoint. Integrate to remove the lowerings by adjointness. The remaining derivatives of the initial square pair nonnegatively via one-parameter Jacobi connections, with a one-step weight correction by orthogonality at the other end.

For all a,b>0, all p≥2 and all 0≤k≤p the iterate is nonnegative at both endpoints 0 and 1, without parameter ordering or the order-three test. At order p=2m+e, e=0 or 1, the initial polynomial is x^e times the square of P_m^(b,a−1+e)(2x−1). At step k, q=p−k, apply x(1−x) times the second derivative, plus [a−(a+b)x] times the first derivative, plus q(q+a+b−1) times the polynomial.
-/

open Polynomial
set_option maxHeartbeats 2800000
set_option maxRecDepth 3200
namespace JF
noncomputable section
variable {a b c : ℝ} {W : Func} {m n : ℕ} {f g : ℝ[X]}

def R (n : ℝ) (f : ℝ[X]) := C n*f-X*derivative f
def Q (a b n : ℝ) (f : ℝ[X]) := L a b f+C (n*(n+a+b-1))*f

theorem commute (a b n : ℝ) (f : ℝ[X]) :
    R (n-1) (Q a b n f) = Q a (b+1) (n-1) (R n f) := by
  simp [R,Q,L,σ,τ,derivative_mul]
  ring
theorem Rdeg (df : f.natDegree ≤ n+1) : (R ((n:ℝ)+1) f).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  unfold R
  rw [coeff_sub,coeff_C_mul,euler_coeff]
  rcases eq_or_lt_of_le (show n+1 ≤ j from hj) with e|e
  · subst j;push_cast;ring
  rw [coeff_eq_zero_of_natDegree_lt (df.trans_lt e)];ring

theorem R0 (df : f.natDegree ≤ 0) : R 0 f=0 := by
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero df)]
  simp [R]

theorem Rmul (n m : ℝ) (f g : ℝ[X]) :
    R (n+m) (f*g)=R n f*g+f*R m g := by
  simp [R,derivative_mul];ring

def cut (q n : ℕ) (f : ℝ[X]) : ℝ[X] := match q with
  | 0 => f
  | j+1 => cut j (n-1) (R n f)

theorem cut_add (q n : ℕ) (f g : ℝ[X]) : cut q n (f+g)=cut q n f+cut q n g := by
  induction q generalizing f g n with
  | zero => rfl
  | succ j ih =>
    have r : R (n:ℝ) (f+g)=R n f+R n g := by simp [R];ring
    simp only [cut,r,ih]

theorem cut_pass (q n : ℕ) (hq : q ≤ n) (a b : ℝ) (f : ℝ[X]) :
    cut q n (Q a b (↑n+1) f) = Q a (b+q) (↑(n-q:ℕ)+1) (cut q (n+1) f) := by
  induction q generalizing n b f with
  | zero => simp [cut]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [cut,Nat.add_sub_cancel,show n+1-(j+1)=n-j by omega]
      have eq := commute a b (↑(n+1:ℕ)+1) f
      rw [add_sub_cancel_right] at eq
      rw [eq,show (↑(n+1+1:ℕ):ℝ)=↑(n+1:ℕ)+1 by push_cast;ring,
          show b+↑(j+1:ℕ)=b+1+(j:ℝ) by push_cast;ring]
      rw [show (↑(n+1:ℕ):ℝ)=n+1 by exact Nat.cast_succ n]
      apply ih
      omega

theorem cut_end (n : ℕ) (f : ℝ[X]) (df : f.natDegree ≤ n) :
    cut n n f=C ((n.factorial:ℝ)*f.eval 0) := by
  induction n generalizing f with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero df)]
    simp [cut]
  | succ n ih =>
    rw [cut,Nat.add_sub_cancel,Nat.cast_succ,ih _ (Rdeg df)]
    simp only [R,eval_sub,eval_mul,eval_C,eval_X,zero_mul,sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    congr 1
    ring

structure Mode (a b : ℝ) (n : ℕ) (f : ℝ[X]) : Prop where
  deg : f.natDegree ≤ n
  eq : Q a b n f=0

theorem Mode.eig (h : Mode a b n f) : L a b f= -C ((n:ℝ)*(n+a+b-1))*f := by
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left h.eq

theorem Mode.down (h : Mode a b (n+1) f) : Mode a (b+1) n (R ((n:ℝ)+1) f) := by
  refine ⟨Rdeg h.deg,?_⟩
  have s := commute a b (n+1) f
  have e := h.eq
  rw [Nat.cast_succ] at e
  rw [add_sub_cancel_right,e] at s
  rw [←s];simp [R]

theorem Mode.up (h : Mode a b (n+1) f) :
    let r := (n:ℝ)+1
    Mode a (b+1) (n+1) (C (2*r+a+b-1)*f-R r f) := by
  intro r
  refine ⟨(natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans h.deg)
    ((Rdeg h.deg).trans (by omega))),?_⟩
  have e1 : Q a (b+1) r f=R r f := by
    have u := h.eq
    rw [Nat.cast_succ] at u
    unfold Q L τ at u
    unfold Q R L τ r
    simp only [map_add,map_sub,map_mul,map_one] at u ⊢
    linear_combination u
  have e2 : Q a (b+1) r (R r f) = C (2*r+a+b-1)*R r f := by
    have u : Q a (b+1) (n:ℝ) (R r f)=0 := h.down.eq
    unfold Q at u ⊢
    unfold r at u ⊢
    simp only [map_add,map_sub,map_mul,map_one,show (C (2:ℝ):ℝ[X])=2 by
      rw [show (2:ℝ)=1+1 by norm_num,map_add,map_one];norm_num] at u ⊢
    linear_combination u
  have eq (c : ℝ) (f g : ℝ[X]) : Q a (b+1) r (C c*f-g) =
      C c*Q a (b+1) r f-Q a (b+1) r g := by simp [Q,L,derivative_mul];ring
  rw [Nat.cast_succ]
  change Q a (b+1) r _ = 0
  rw [eq,e1,e2,sub_self]

theorem Mode.coeff (h : Mode a b n f) (ha : 0<a) (j : ℕ) :
    f.coeff j=(-1)^j*(f.coeff 0*JacobiFirstIterate.edge n a (a+b-1) j) :=
  JacobiFirstIterate.coeff_edge f n a b ha h.eq j

theorem diag (ha : 0<a) (hb : 0<b) (w : good W a b) (pw : 0<W 1)
    (u : Mode a b m f) (v : Mode a b n g)
    (sg : 0 ≤ f.coeff 0*g.coeff 0) : 0 ≤ W (f*g) := by
  rcases lt_trichotomy m n with l|l|l
  · rw [mul_comm,orth w ha hb n g v.eig f fun j hj =>
        coeff_eq_zero_of_natDegree_lt (u.deg.trans_lt (l.trans_le hj))]
  · subst n
    have eq : C (f.coeff 0)*g=C (g.coeff 0)*f := by
      ext j
      rw [coeff_C_mul,coeff_C_mul,v.coeff ha j,u.coeff ha j]; ring
    by_cases z : f.coeff 0=0
    · have e : f=0 := by ext j;rw [u.coeff ha j,z];simp
      simp [e]
    have nz : f ≠ 0 := by intro e;rw [e,coeff_zero] at z;exact z rfl
    have nn := eigen_sq m a b ha hb W w pw f u.deg nz u.eig
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero z)
    rw [sq,mul_assoc,←cmul,←mul_assoc,mul_comm (C _) f,mul_assoc,eq,
        ←mul_assoc,mul_comm f (C _),mul_assoc,cmul,←mul_assoc,←sq f]
    exact mul_nonneg sg nn.le
  rw [orth w ha hb m f u.eig g fun j hj =>
        coeff_eq_zero_of_natDegree_lt (v.deg.trans_lt (l.trans_le hj))]
end
end JF
namespace JF
noncomputable section
variable {a b : ℝ} {W : Func} {m n : ℕ} {f g : ℝ[X]}

theorem Rcoeff (r : ℝ) (f : ℝ[X]) : (R r f).coeff 0=r*f.coeff 0 := by
  simp [R]

theorem raise_pair (ha : 0<a) (hb : 0<b) (t : ℕ)
    (base : ∀ n f, Mode a (b+t) n f → 0 ≤ f.coeff 0*g.coeff 0 → 0 ≤ W (f*g))
    (v : Mode a b m f) (sg : 0 ≤ f.coeff 0*g.coeff 0) : 0 ≤ W (f*g) := by
  induction t generalizing b m f with
  | zero => simp only [Nat.cast_zero,add_zero] at base;exact base m f v sg
  | succ t ih =>
    have nextB : ∀ n f, Mode a (b+1) n f → 0 ≤ f.coeff 0*g.coeff 0 → 0 ≤ W (f*g) := by
      intro n f h s
      exact ih (by positivity : 0 < b+1) (by
        rw [show b+1+(t:ℝ)=b+(↑(t+1:ℕ):ℝ) by push_cast;ring];exact base) h s
    cases m with
    | zero =>
      apply nextB 0 _ _ sg
      refine ⟨v.deg,?_⟩
      rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero v.deg)]
      simp [Q,L]
    | succ m =>
      let r := (m:ℝ)+1
      let d := 2*r+a+b-1
      have pr : 1 ≤ r := by unfold r;linarith [Nat.cast_nonneg (α:=ℝ) m]
      have down := nextB _ _ v.down (by
        rw [Rcoeff,mul_assoc];exact mul_nonneg (by positivity) sg)
      have up := nextB _ _ v.up (by
        change 0 ≤ (C d*f-R r f).coeff 0*g.coeff 0
        rw [coeff_sub,coeff_C_mul,Rcoeff,←sub_mul,mul_assoc]
        exact mul_nonneg (by unfold d;linarith) sg)
      change 0 ≤ W ((C d*f-R r f)*g) at up
      rw [sub_mul,map_sub,mul_assoc,cmul] at up
      apply nonneg_of_mul_nonneg_right _ (show 0<d by unfold d;linarith)
      change 0 ≤ W (R r f*g) at down
      linarith only [up,down]

theorem align (ha : 0<a) (hb : 0<b) {i j q : ℕ}
    (w : good W a (b+q)) (pw : 0<W 1) (li : i+1 ≤ q) (lj : j+1 ≤ q)
    (u : Mode a (b+1+i) m f) (v : Mode a (b+1+j) n g)
    (sg : 0 ≤ f.coeff 0*g.coeff 0) : 0 ≤ W (f*g) := by
  apply raise_pair ha (by positivity) (q-(i+1)) _ u sg
  rw [show b+1+i+↑(q-(i+1):ℕ)=b+q by rw [Nat.cast_sub li,Nat.cast_succ];ring]
  intro l F h s
  rw [mul_comm]
  apply raise_pair ha (by positivity) (q-(j+1)) _ v (by rw [mul_comm];exact s)
  rw [show b+1+j+↑(q-(j+1):ℕ)=b+q by rw [Nat.cast_sub lj,Nat.cast_succ];ring]
  intro r G h' s'
  exact diag ha (by positivity) w pw h' h s'

theorem good.right (w : good W a b) (q : ℕ) :
    good (tilt W ((1-X)^q)) a (b+q) := by
  induction q with
  | zero => simpa only [good,tilt_app,pow_zero,one_mul,Nat.cast_zero,add_zero] using w
  | succ q ih =>
    simpa only [good,tilt_app,pow_succ,mul_assoc,Nat.cast_succ,add_assoc] using ih.y

theorem good.right_pos (w : good W a b) (ha : 0<a) (hb : 0<b) (pw : 0<W 1)
    (q : ℕ) : 0 < tilt W ((1-X)^q) 1 := by
  induction q with
  | zero => simpa [tilt_app] using pw
  | succ q ih =>
    have l := (w.right q).mean
    have e : 0 < tilt W ((1-X)^q) (1-X) := by
      rw [map_sub]
      apply pos_of_mul_pos_right _ (by positivity : 0 ≤ a+(b+q))
      linarith only [l,mul_pos (by positivity : 0 < b+q) ih]
    simpa only [tilt_app,mul_one,pow_succ] using e

theorem vanish (ha : 0<a) (hb : 0<b) (w : good W a b) {q : ℕ} (pq : 1 ≤ q)
    (u : Mode a (b+1) m f) (dg : g.natDegree+q ≤ m) :
    (tilt W ((1-X)^q)) (f*g)=0 := by
  have d : ((1-X)^(q-1)*g).natDegree < m := by
    apply natDegree_mul_le.trans_lt
    rw [natDegree_pow]
    have t : (1-X:ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have r := Nat.mul_le_mul_left (q-1) t
    omega
  rw [tilt_app,show (1-X)^q*(f*g)=(1-X)*(f*((1-X)^(q-1)*g)) by
    conv_lhs => rw [show q=q-1+1 by omega,pow_succ]
    ring]
  exact orth w.y ha (by positivity) m f u.eig _ fun j hj =>
    coeff_eq_zero_of_natDegree_lt (d.trans_le hj)

theorem cut0 (t l : ℕ) : cut t l 0=0 := by
  induction t generalizing l with
  | zero => rfl
  | succ j ij => rw [cut,show R (l:ℝ) 0=0 by simp [R],ij]

theorem combine {q : ℕ}
    (base : ∀ {m n i j : ℕ} {f g : ℝ[X]}, i+j=q → m+i=n+j →
       Mode a (b+i) m f → Mode a (b+j) n g →
       0 ≤ f.coeff 0*g.coeff 0 → 0 ≤ W (f*g))
    (t i j : ℕ) (qt : t+i+j=q) (bal : m+i=n+j)
    (u : Mode a (b+i) m f) (v : Mode a (b+j) n g)
    (sg : 0 ≤ f.coeff 0*g.coeff 0) :
    0 ≤ W (cut t (m+n) (f*g)) := by
  induction t generalizing m n i j f g with
  | zero => rw [cut];exact base (by omega) bal u v sg
  | succ t ih =>
    rw [cut,Nat.cast_add,Rmul,cut_add,map_add]
    apply add_nonneg
    · cases m with
      | zero => simp [R0 u.deg,cut0]
      | succ m =>
        rw [Nat.cast_succ,show m+1+n-1=m+n by omega]
        have s := u.down
        rw [show b+i+1=b+↑(i+1:ℕ) by push_cast;ring] at s
        apply ih (i+1) j (by omega) (by omega) s v
        rw [Rcoeff,mul_assoc]
        exact mul_nonneg (by positivity) sg
    · cases n with
      | zero => simp [R0 v.deg,cut0]
      | succ n =>
        rw [Nat.cast_succ,show m+(n+1)-1=m+n by omega]
        have s := v.down
        rw [show b+j+1=b+↑(j+1:ℕ) by push_cast;ring] at s
        apply ih i (j+1) (by omega) (by omega) u s
        rw [Rcoeff,mul_left_comm]
        exact mul_nonneg (by positivity) sg

theorem pair (ha : 0<a) (hb : 0<b) (w : good W a b) (pw : 0<W 1)
    (q : ℕ) (pq : 1 ≤ q) (t i j : ℕ) (qt : t+i+j=q) (bal : m+i=n+j)
    (u : Mode a (b+1+i) m f) (v : Mode a (b+1+j) n g)
    (sg : 0 ≤ f.coeff 0*g.coeff 0) :
    0 ≤ tilt W ((1-X)^q) (cut t (m+n) (f*g)) := by
  refine combine (q:=q) (b:=b+1) (a:=a) ?_ t i j qt bal u v sg
  intro m n i j f g qt bal u v sg
  by_cases iz : i=0
  · subst i
    simp only [Nat.cast_zero,add_zero] at u
    have := v.deg
    rw [vanish ha hb w pq u (by omega)]
  by_cases jz : j=0
  · subst j
    simp only [Nat.cast_zero,add_zero] at v
    have := u.deg
    rw [mul_comm,vanish ha hb w pq v (by omega)]
  exact align ha hb (w.right q) (w.right_pos ha hb pw q) (i:=i) (j:=j) (by omega) (by omega) u v sg
end
end JF
namespace JF
noncomputable section
variable {a b : ℝ} {W : Func} {m n : ℕ} {f g : ℝ[X]}

theorem cut_pow (q n e : ℕ) (hq : q ≤ n) (f : ℝ[X]) :
    cut q (e+n) (X^e*f) = X^e*cut q n f := by
  induction q generalizing n f with
  | zero => rfl
  | succ q ih =>
    have eq : R (e:ℝ) (X^e)=0 := by
      ext j
      rw [R,coeff_sub,coeff_C_mul,euler_coeff,coeff_X_pow,coeff_zero]
      split
      · subst j;ring
      ring
    rw [cut,cut,Nat.cast_add,Rmul,eq,zero_mul,zero_add,show e+n-1=e+(n-1) by omega]
    exact ih _ (by omega) _

theorem mode0 (a b : ℝ) (n : ℕ) :
    Mode a (b+1) n (shifted_jacobi_polynomial n b (a-1)) := by
  refine ⟨upper _ _ _,?_⟩
  have e := JacobiFirstIterate.jacobi_ode n b (a-1)
  rw [sub_add_cancel] at e
  exact e

theorem Cut_at_zero (a b : ℝ) (ha : 0<a) (hb : 0<b) (w : good W a b) (pw : 0<W 1)
    (p k : ℕ) (hk : k ≤ p) (T : ℕ → ℝ[X])
    (step : ∀ j, T (j+1)=Q a b ((p:ℝ)-j) (T j))
    (d : (T k).natDegree ≤ p-k)
    (sg : 0 ≤ tilt W ((1-X)^(p-k)) (cut (p-k) p (T 0))) :
    0 ≤ (T k).eval 0 := by
  let q := p-k
  let V := tilt W ((1-X)^q)
  have wv : good V a (b+q) := w.right q
  have pv : 0 < V 1 := w.right_pos ha hb pw q
  have z (i : ℕ) (hi : i+q ≤ p) : 0 ≤ V (cut q (p-i) (T i)) := by
    induction i with
    | zero => exact sg
    | succ i ih =>
      let l := p-(i+1)
      have el : p-i=l+1 := by unfold l;omega
      have e : (p:ℝ)-i=l+1 := by rw [←Nat.cast_sub (by omega : i ≤ p),el,Nat.cast_succ]
      have t := ih (by omega)
      rw [el] at t
      rw [step,e]
      change 0 ≤ V (cut q l _)
      rw [cut_pass _ _ (by unfold l;omega)]
      unfold Q
      rw [map_add,cmul,show ∀ u, V (L a (b+q) u)=0 from fun u => wv (derivative u),zero_add]
      apply mul_nonneg _ t
      apply mul_nonneg (by positivity)
      have : (0:ℝ) ≤ ↑(l-q:ℕ) := Nat.cast_nonneg _
      linarith [Nat.cast_nonneg (α:=ℝ) q]
  have s := z k (by unfold q;omega)
  change 0 ≤ V (cut (p-k) (p-k) _) at s
  rw [cut_end _ _ d,←mul_one (C _),cmul] at s
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left s pv)
    (by exact_mod_cast Nat.factorial_pos (p-k) : 0 < ((p-k).factorial : ℝ))

end
end JF

theorem jacobi_fisher_left_endpoint (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (p : ℕ) (hp : 2 ≤ p) (k : ℕ) (hk : k ≤ p) :
    0 ≤ (jacobi_fisher_iterate a b p k).eval 0 := by
  obtain ⟨W,pw,w⟩ := JF.exists_weight ha hb
  have pos : 0<W 1 := pw.symm ▸ one_pos
  by_cases e : k=p
  · subst k
    obtain ⟨r,pr,_,g⟩ := (jacobi_fisher_last_three_formulas a b ha hb p hp).2
    rw [g,eval_C];positivity
  by_cases kz : k=0
  · rw [kz,jacobi_fisher_iterate,eval_mul,eval_pow,eval_pow,eval_X]
    positivity
  apply JF.Cut_at_zero a b ha hb w pos p k hk _ (fun _ => rfl)
    (JF.iterate a b ha hb w pos p hp k hk).1
  let q := p-k
  let l := p%2
  let n := p/2
  let P := shifted_jacobi_polynomial n b (a-1+l)
  have z : JF.Mode (a+l) (b+1+↑(0:ℕ)) n P := by
    unfold P
    rw [show a-1+(l:ℝ)=a+l-1 by ring,Nat.cast_zero,add_zero]
    exact JF.mode0 _ _ _
  have pv : JF.good (JF.tilt W (X^l)) (a+l) b ∧ 0 < JF.tilt W (X^l) 1 := by
    rcases (show l=0 ∨ l=1 by unfold l;omega) with h|h
    · simp only [h,Nat.cast_zero,add_zero,pow_zero,JF.good,JF.tilt_app,one_mul]
      exact ⟨w,pos⟩
    simp only [h,pow_one,Nat.cast_one,JF.tilt_app,mul_one]
    exact ⟨w.x,pos_of_mul_pos_right (w.mean.symm ▸ mul_pos ha pos) (by positivity : 0 ≤ a+b)⟩
  have pq : 1 ≤ q := by unfold q;omega
  have d := JF.pair (by positivity : 0 < a+l) hb pv.1 pv.2 q pq q 0 0
    (by omega) rfl z z (mul_self_nonneg _)
  have s : q ≤ n+n := by unfold q n;omega
  change 0 ≤ JF.tilt W ((1-X)^q) (JF.cut q p (X^l*P^2))
  rw [show p=l+(n+n) by unfold l n;omega,JF.cut_pow q _ _ s,sq,JF.tilt_app,mul_left_comm]
  exact d
namespace JF
noncomputable section
variable {a b : ℝ} {W : Func} {m n : ℕ} {f g : ℝ[X]}

theorem deficient (ha : 0<a) (hb : 0<b) (w : good W a b) (pw : 0<W 1)
    (u : Mode (a+1) b m f) (v : Mode (a+1) b n g)
    (sg : 0 ≤ f.coeff 0*g.coeff 0) (mn : n ≤ m) : 0 ≤ W (f*g) := by
  have extract (g : ℝ[X]) (d : g.natDegree ≤ m) : W (f*g)=g.coeff 0*W f := by
    have e : tilt W X (f*g.divX)=0 := by
      by_cases mz : m=0
      · rw [eq_C_of_natDegree_eq_zero (by omega : g.natDegree=0),divX_C,mul_zero,map_zero]
      apply orth w.x (by positivity) hb m f u.eig
      intro j hj
      apply coeff_eq_zero_of_natDegree_lt
      rw [natDegree_divX_eq_natDegree_tsub_one];omega
    rw [show f*g=X*(f*g.divX)+C (g.coeff 0)*f by
      conv_lhs => rhs;rw [←g.X_mul_divX_add]
      ring,map_add,cmul]
    rw [tilt_app] at e
    rw [e,zero_add]
  have px : 0 < tilt W X 1 := by
    rw [tilt_app,mul_one]
    exact pos_of_mul_pos_right (w.mean.symm ▸ mul_pos ha pw) (by positivity : 0 ≤ a+b)
  by_cases nz : f.coeff 0=0
  · have e : f=0 := by ext j; rw [u.coeff (by positivity) j,nz];simp
    simp [e]
  have nf : f ≠ 0 := by intro e;rw [e,coeff_zero] at nz;exact nz rfl
  have ni := eigen_sq m _ _ (by positivity) hb _ w.x px f u.deg nf u.eig
  rw [tilt_app] at ni
  let G := (1-X)*derivative f+C (m:ℝ)*f
  have ort : tilt W X (f*G)=0 := by
    apply orth w.x (by positivity) hb m f u.eig
    intro j hj
    unfold G
    rw [sub_mul,one_mul,coeff_add,coeff_sub,coeff_C_mul,coeff_derivative,euler_coeff,
      coeff_eq_zero_of_natDegree_lt (show f.natDegree < j+1 from u.deg.trans_lt (by omega))]
    rcases eq_or_lt_of_le hj with e|e
    · rw [e];ring
    rw [coeff_eq_zero_of_natDegree_lt (u.deg.trans_lt e)]
    ring
  have vt := w (f^2)
  rw [show σ*derivative (f^2)+τ a b*f^2 =
      C 2*(X*(f*G))+C a*f^2-C (a+b+2*m)*(X*f^2) by unfold G;simp [σ,τ,derivative_pow];ring,
      map_sub,map_add,cmul,cmul,cmul] at vt
  rw [tilt_app] at ort
  have sf : 0 ≤ W (f*f) := by
    rw [←sq]
    apply nonneg_of_mul_nonneg_right _ ha
    linarith only [vt,ort,mul_nonneg (by positivity : 0 ≤ a+b+2*(m:ℝ)) ni.le]
  rw [extract _ u.deg] at sf
  rw [extract _ (v.deg.trans mn)]
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero nz)
  rw [show f.coeff 0^2*(g.coeff 0*W f)=(f.coeff 0*g.coeff 0)*(f.coeff 0*W f) by ring]
  exact mul_nonneg sg sf

theorem deficient_square (ha : 0<a) (hb : 0<b) (w : good W a b) (pw : 0<W 1)
    (u : Mode (a+1) b m f) (q : ℕ) :
    0 ≤ tilt W ((1-X)^q) (cut q (m+m) (f*f)) := by
  have v : Mode (a+1) (b+↑(0:ℕ)) m f := by simpa using u
  refine combine (q:=q) (b:=b) (a:=a+1) ?_ q 0 0 (by omega) rfl v v (mul_self_nonneg _)
  intro m n i j f g qt bal u v sg
  apply raise_pair (by positivity) (by positivity) (q-i) _ u sg
  rw [show b+i+↑(q-i:ℕ)=b+q by rw [Nat.cast_sub (by omega : i ≤ q)];ring]
  intro z F s r
  rw [mul_comm]
  apply raise_pair (by positivity) (by positivity) (q-j) _ v (by rw [mul_comm];exact r)
  rw [show b+j+↑(q-j:ℕ)=b+q by rw [Nat.cast_sub (by omega : j ≤ q)];ring]
  intro t G h l
  rcases le_total z t with e|e
  · exact deficient ha (by positivity) (w.right q) (w.right_pos ha hb pw q) h s l e
  rw [mul_comm]
  exact deficient ha (by positivity) (w.right q) (w.right_pos ha hb pw q) s h (by rw [mul_comm];exact l) e

theorem cut_C (q n : ℕ) (c : ℝ) (f : ℝ[X]) :
    cut q n (C c*f)=C c*cut q n f := by
  induction q generalizing n f with
  | zero => rfl
  | succ q ih =>
    rw [cut,cut,show R n (C c*f)=C c*R n f by simp [R,derivative_mul];ring,ih]

theorem cut_y (q n : ℕ) (hq : q+1 ≤ n) (f : ℝ[X]) :
    cut (q+1) (n+1) ((1-X)*f)=
      C ((q:ℝ)+1)*cut q n f+(1-X)*cut (q+1) n f := by
  induction q generalizing n f with
  | zero =>
    rw [cut,cut,cut,cut,cut,Nat.cast_succ]
    simp [R,derivative_mul];ring
  | succ q ih =>
    cases n with
    | zero => omega
    | succ n =>
      have p : R 1 (1-X)=1 := by simp [R]
      have c (i : ℕ) : cut (i+1) (n+1) f=cut i n (R (↑(n+1:ℕ)) f) := by rw [cut,Nat.add_sub_cancel]
      rw [cut,Nat.add_sub_cancel,Nat.cast_succ,add_comm (↑(n+1:ℕ):ℝ),Rmul,p,one_mul,cut_add,
          ih n (by omega),c q,c (q+1),Nat.cast_succ]
      simp [map_add];ring

theorem mirror_Q (a b r : ℝ) (f : ℝ[X]) :
    (Q a b r f).comp (1-X) = Q b a r (f.comp (1-X)) := by
  apply Polynomial.funext
  intro x
  simp [Q,L,τ,σ,derivative_comp]
  ring

theorem mirror_mode (m : ℕ) (a b : ℝ) :
    Mode (b+1) a m ((shifted_jacobi_polynomial m b (a-1)).comp (1-X)) := by
  have u := mode0 a b m
  refine ⟨natDegree_comp_le.trans ((Nat.mul_le_mul u.deg
    ((natDegree_sub_le _ _).trans (by simp : max (1:ℝ[X]).natDegree X.natDegree ≤ 1))).trans
      (by simp)),?_⟩
  rw [←mirror_Q,u.eq,zero_comp]

end
end JF
open Polynomial
theorem jacobi_fisher_right_endpoint (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (p : ℕ) (hp : 2 ≤ p) (k : ℕ) (hk : k ≤ p) :
    0 ≤ (jacobi_fisher_iterate a b p k).eval 1 := by
  obtain ⟨U,pu,u⟩ := JF.exists_weight ha hb
  have deg := (JF.iterate a b ha hb u (pu.symm ▸ one_pos) p hp k hk).1
  obtain ⟨W,pw,w⟩ := JF.exists_weight hb ha
  have pos : 0<W 1 := pw.symm ▸ one_pos
  by_cases kz : k=0
  · rw [kz,jacobi_fisher_iterate,eval_mul,eval_pow,eval_pow,eval_X]
    positivity
  let T := fun j => (jacobi_fisher_iterate a b p j).comp (1-X)
  have d : (T k).natDegree ≤ p-k := natDegree_comp_le.trans ((Nat.mul_le_mul deg
    ((natDegree_sub_le _ _).trans (by simp : max (1:ℝ[X]).natDegree X.natDegree ≤ 1))).trans
    (by simp))
  have step (j : ℕ) : T (j+1)=JF.Q b a ((p:ℝ)-j) (T j) :=
    JF.mirror_Q a b _ _
  rw [show (jacobi_fisher_iterate a b p k).eval 1=(T k).eval 0 by simp [T]]
  apply JF.Cut_at_zero b a hb ha w pos p k hk T step d
  let q := p-k
  let n := p/2
  have start : T 0 = (1-X)^(p%2)*((shifted_jacobi_polynomial n b (a-1+↑(p%2:ℕ))).comp (1-X))^2 := by
    unfold T n
    rw [jacobi_fisher_iterate,mul_comp,pow_comp,X_comp,pow_comp]
  rw [start]
  rcases (show p%2=0 ∨ p%2=1 by omega) with r|r
  · rw [r,pow_zero,one_mul,Nat.cast_zero,add_zero,sq]
    have l := JF.deficient_square hb ha w pos (JF.mirror_mode n a b) q
    change 0 ≤ JF.tilt W ((1-X)^q) (JF.cut q p _)
    rw [show p=n+n by unfold n;omega]
    exact l
  rw [r,pow_one,Nat.cast_one,show a-1+1=a+1-1 by ring,sq]
  let F := (shifted_jacobi_polynomial n b (a+1-1)).comp (1-X)
  have mode : JF.Mode (b+1) (a+1) n F := JF.mirror_mode n (a+1) b
  have py : 0 < JF.tilt W (1-X) 1 := by simpa using w.right_pos hb ha pos 1
  have right (j : ℕ) := JF.deficient_square hb (by positivity) w.y py mode j
  change 0 ≤ JF.tilt W ((1-X)^q) (JF.cut q p ((1-X)*(F*F)))
  have pm : p=n+n+1 := by unfold n;omega
  have qq : q ≤ n+n := by unfold q;omega
  rw [pm]
  generalize q = u at qq ⊢
  cases u with
  | zero => simpa only [JF.cut,JF.tilt_app,pow_zero,one_mul] using right 0
  | succ j =>
    rw [JF.cut_y j _ qq,map_add,JF.cmul]
    apply add_nonneg
    · apply mul_nonneg (by positivity)
      simpa only [JF.tilt_app,pow_succ,mul_assoc,mul_left_comm,mul_comm] using right j
    simpa only [JF.tilt_app,mul_assoc,mul_left_comm,mul_comm] using right (j+1)

theorem jacobi_fisher_endpoints_nonneg (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (p : ℕ) (hp : 2 ≤ p) (k : ℕ) (hk : k ≤ p) :
    0 ≤ (jacobi_fisher_iterate a b p k).eval 0 ∧
    0 ≤ (jacobi_fisher_iterate a b p k).eval 1 := by
  exact ⟨jacobi_fisher_left_endpoint a b ha hb p hp k hk,
    jacobi_fisher_right_endpoint a b ha hb p hp k hk⟩
