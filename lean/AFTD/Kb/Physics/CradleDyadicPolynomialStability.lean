import AFTD.Prelude
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# cradle_dyadic_polynomial_stability

Topic: classical_mechanics   Node: 18c9f397aaf2

Provenance: helper lemma. AFTD helper for the moment comparison in OP-3551, proposed by AFTD on arXiv:2008.01685, Sections III–V.

For a finite real grid x starting at zero with every other node at least one, consider two nonnegative weight functions w and z with |w−z| ≤ e w and 0 ≤ e ≤ 1/100. Let p and q be real polynomials of degree at most d, equal to 1 at zero and orthogonal to polynomials of lower degree than d under w and z respectively. Assume the z-weighted squared norm of q is positive. Take 0 < a ≤ 1 and L a natural number with max x ≤ a·2^L. When w₀ is nonzero assume a times the w-weighted squared norm of p is at most w₀. The two weighted squared norms bound each other up to the factor (1+40e)^(2(L+1)+1).
-/

namespace CradleScale
open Finset Polynomial
open CradleCuts hiding P
noncomputable section

variable {n d : ℕ} {x w z : Vec n} {p q : ℝ[X]} {a b e r s : ℝ}
def E (w : Vec n) (v : Vec n) := ∑ i, w i * (v i)^2
def ev (x : Vec n) (p : ℝ[X]) : Vec n := fun i => p.eval (x i)
def proj (x w : Vec n) (p q : ℝ[X]) := ∑ i, w i * p.eval (x i) * q.eval (x i)
def ort (x w : Vec n) (p : ℝ[X]) (d : ℕ) :=
  ∀ f : ℝ[X], f.natDegree < d → proj x w p f = 0
def wt (x w : Vec n) (a : ℝ) : Vec n := fun i => w i/(x i+a)
def err (v u : Vec n) (r : ℝ) : Vec n := fun i => v i-r*u i
def near (e : ℝ) (w z : Vec n) :=
  ∀ i, |w i-z i| ≤ e*w i
def matchE (w v u : Vec n) (e r : ℝ) :=
  E w (err v u r) ≤ 4*e^2*E w v

theorem ep (pw : ∀ i, 0 ≤ w i) (v : Vec n) : 0 ≤ E w v :=
  sum_nonneg fun i _ => mul_nonneg (pw i) (sq_nonneg _)
theorem wp (px : ∀ i, 0 ≤ x i) (pw : ∀ i, 0 ≤ w i) (pa : 0 ≤ a) (i) :
    0 ≤ wt x w a i := div_nonneg (pw i) (add_nonneg (px i) pa)
theorem ec {t : ℝ} (h : ∀ i, w i ≤ t*z i) (v : Vec n) : E w v ≤ t*E z v := by
  rw [E,E,mul_sum]
  exact sum_le_sum fun i _ => by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

theorem vanish {p : ℝ[X]} (dp : p.natDegree ≤ d) (h : p.eval (-a) = 0) :
    ∃ f : ℝ[X], (f=0 ∨ f.natDegree < d) ∧
      ∀ x : ℝ, p.eval x = (x+a)*f.eval x := by
  obtain ⟨f,hf⟩ := dvd_iff_isRoot.mpr (show IsRoot p (-a) from h)
  refine ⟨f,?_,fun t => by simp [hf,sub_eq_add_neg]⟩
  by_cases e : f=0
  · exact Or.inl e
  rw [hf,natDegree_mul (X_sub_C_ne_zero _) e,natDegree_X_sub_C] at dp
  right;omega

theorem ort_zero (op : ort x w p d) (f : ℝ[X]) (l : f=0 ∨ f.natDegree < d) :
    proj x w p f = 0 := by
  rcases l with l|l
  · simp [proj,l]
  · exact op f l

theorem nonroot (dp : p.natDegree ≤ d) (op : ort x w p d)
    (px : ∀ i, 0 ≤ x i) (pw : ∀ i, 0 ≤ w i)
    (pos : 0 < E w (ev x p)) (pa : 0 < a) : p.eval (-a) ≠ 0 := by
  intro h
  obtain ⟨f,l,u⟩ := vanish dp h
  have t := ort_zero op f l
  have m (i) : 0 ≤ w i * p.eval (x i) * f.eval (x i) := by
    rw [u]
    nlinarith only [mul_nonneg (mul_nonneg (pw i) (add_nonneg (px i) pa.le)) (sq_nonneg (f.eval (x i)))]
  apply pos.not_ge
  exact sum_nonpos fun i _ => by
    have s := single_le_sum (f := fun j => w j * p.eval (x j) * f.eval (x j))
      (fun j _ => m j) (mem_univ i)
    change _ ≤ proj x w p f at s
    have v := mul_le_mul_of_nonneg_right (s.trans_eq t) (add_nonneg (px i) pa.le)
    rw [u] at v
    unfold ev;rw [u];linarith only [v]

theorem scalar (pe : 0 ≤ e) (ue : e ≤ 1/100) {w z p u : ℝ}
    (pw : 0 ≤ w) (h : |w-z| ≤ e*w) :
    w*(p-u)^2 ≤ 4*e^2*(w*p^2)+2*(w*p*(p-u)-z*u*(p-u)) := by
  have b := (abs_le.mp h).2
  have s := abs_mul p (p-u)
  have t := abs_le.mp ((abs_mul (w-z) (p*(p-u))).trans_le
    (mul_le_mul_of_nonneg_right h (abs_nonneg _)))
  have d := t.1
  rw [s] at d
  have a := mul_nonneg pw (sq_nonneg (2*e*|p|-|p-u|))
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at a
  linarith only [d,a,mul_nonneg (sq_nonneg e) (mul_nonneg pw (sq_nonneg p)),mul_le_mul_of_nonneg_right b (sq_nonneg (p-u)),
    mul_le_mul_of_nonneg_right ue (mul_nonneg pw (sq_nonneg (p-u))),mul_nonneg pw (sq_nonneg (p-u))]

theorem fit (dp : p.natDegree ≤ d) (dq : q.natDegree ≤ d)
    (op : ort x w p d) (oq : ort x z q d) (pw : ∀ i, 0 ≤ w i)
    (pe : 0 ≤ e) (ue : e ≤ 1/100) (ne : near e w z)
    (den : ∀ i, 0 ≤ x i+a) (zero : ∀ i, x i+a=0 → w i=0) (h : p.eval (-a) = r*q.eval (-a)) :
    matchE (wt x w a) (ev x p) (ev x q) e r := by
  obtain ⟨f,l,u⟩ := vanish (p:=p-C r*q) (a:=a) (d:=d)
    (natDegree_sub_le _ _ |>.trans (max_le dp ((natDegree_C_mul_le _ _).trans dq)))
    (by simp [h])
  have b (i) : err (ev x p) (ev x q) r i = (x i+a)*f.eval (x i) := by
    simpa [err,ev] using u (x i)
  have t (i) :
      wt x w a i * (err (ev x p) (ev x q) r i)^2 ≤
      4*e^2 * (wt x w a i * (ev x p i)^2) +
      2*(w i*p.eval (x i)*f.eval (x i)-r*(z i*q.eval (x i)*f.eval (x i))) := by
    have c := scalar (p:=ev x p i) (u:=r*ev x q i) pe ue (pw i) (ne i)
    change w i * (err (ev x p) (ev x q) r i)^2 ≤
      4*e^2*(w i*(ev x p i)^2) + 2*(w i*ev x p i*err (ev x p) (ev x q) r i -
        z i*(r*ev x q i)*err (ev x p) (ev x q) r i) at c
    rw [b] at c ⊢
    rcases (den i).eq_or_lt with u|u
    · have z1 := zero i u.symm
      have d1 := ne i
      rw [z1] at d1
      have z2 : z i=0 := by simpa using d1
      simp [wt,z1,z2]
    unfold wt
    apply le_of_mul_le_mul_left _ u
    rw [←mul_assoc (x i+a),mul_div_cancel₀ _ u.ne']
    simp only [ev] at c ⊢
    field_simp
    linarith only [c]
  have v := sum_le_sum (s:=univ) fun i _ => t i
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_sub_distrib,←mul_sum] at v
  change _ ≤ _ + 2*(proj x w p f-r*proj x z q f) at v
  rw [ort_zero op f l,ort_zero oq f l,mul_zero,sub_zero,mul_zero,add_zero] at v
  exact v


variable {u v : Vec n}

theorem normsq (pw : ∀ i, 0 ≤ w i) :
    E w v ≤ 2*E w (err v u r)+2*r^2*E w u := by
  rw [E,E,E,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold err
  linarith only [mul_nonneg (pw i) (sq_nonneg (v i-2*r*u i))]

theorem difference (pw : ∀ i, 0 ≤ w i) :
    (s-r)^2*E w u ≤ 2*E w (err v u r)+2*E w (err v u s) := by
  rw [E,E,E,mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold err
  linarith only [mul_nonneg (pw i) (sq_nonneg (2*v i-(s+r)*u i))]

theorem shift {b : ℝ} (pa : 0 ≤ a) (ab : a ≤ b) (ba : b ≤ 2*a)
    (px : ∀ i, 0 ≤ x i) (pw : ∀ i, 0 ≤ w i)
    (fr : matchE (wt x w a) v u e r) :
    E (wt x w b) (err v u r) ≤ 8*e^2*E (wt x w b) v := by
  have s (i) : wt x w b i ≤ 1*wt x w a i ∧ wt x w a i ≤ 2*wt x w b i := by
    rcases (add_nonneg (px i) pa).eq_or_lt with h|h
    · have z : x i+b = 0 := by linarith [px i]
      simp [wt,←h,z]
    have t : 0 < x i+b := by linarith
    unfold wt
    rw [one_mul,←mul_div_assoc,div_le_div_iff₀ t h,div_le_div_iff₀ h t]
    constructor <;> nlinarith [pw i,px i]
  have l := ec (fun i => (s i).1) (err v u r)
  have m := ec (fun i => (s i).2) v
  unfold matchE at fr
  linarith only [l,fr,mul_le_mul_of_nonneg_left m (sq_nonneg e)]

theorem step_ratio (pw : ∀ i, 0 ≤ w i)
    (pu : 0 < E w u) (pe : 0 ≤ e) (se : e ≤ 1/100)
    (fr : E w (err v u r) ≤ 8*e^2*E w v)
    (fs : E w (err v u s) ≤ 8*e^2*E w v) : |s| ≤ (1+16*e)*|r| := by
  have a : E w v ≤ 4*r^2*E w u := by
    have z : 16*e^2 ≤ 1/2 := by nlinarith
    linarith only [fr,normsq (v:=v) (u:=u) (r:=r) pw,mul_le_mul_of_nonneg_right z (ep pw v)]
  have t : |s-r| ≤ 16*e*|r| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,sq_abs]
    apply le_of_mul_le_mul_right _ pu
    linarith only [fr,fs,difference (v:=v) (u:=u) (s:=s) (r:=r) pw,
      mul_le_mul_of_nonneg_left a (sq_nonneg e),mul_nonneg (sq_nonneg e) (ep pw v)]
  linarith only [t,abs_sub_abs_le_abs_sub s r]

theorem adapt (pw : ∀ i, 0 ≤ w i) (hz : near e w z) (pe : 0 ≤ e) (se : e ≤ 1/100)
    (fr : E w (err v u r) ≤ 8*e^2*E w v) :
    r^2*E z u ≤ (1+40*e)*E w v ∧ E w v ≤ (1+40*e)*(r^2*E z u) := by
  have v0 := ep pw v
  have u0 := ep pw u
  have a (i) :
      |r^2*(w i*(u i)^2)-w i*(v i)^2| * e ≤
        2*(w i*(err v u r i)^2)+e^2*(w i*(v i)^2) := by
    rw [←abs_of_nonneg pe,←abs_mul,abs_of_nonneg pe,abs_le]
    unfold err
    constructor
    · linarith only [mul_nonneg (pw i) (sq_nonneg ((v i-r*u i)-e*v i)),
        mul_nonneg (mul_nonneg (pw i) (sq_nonneg (v i-r*u i))) pe,
        mul_nonneg (pw i) (sq_nonneg (v i-r*u i))]
    · linarith only [mul_nonneg (pw i) (sq_nonneg ((v i-r*u i)+e*v i)),
        mul_le_mul_of_nonneg_left (show e ≤ 1 by linarith)
          (mul_nonneg (pw i) (sq_nonneg (v i-r*u i)))]
  have v1 : |r^2*E w u-E w v| ≤ 17*e*E w v := by
    rcases pe.eq_or_lt with z|z
    · subst e
      have t (i) : w i*(v i-r*u i)^2=0 := by
        have tt := single_le_sum (f:=fun j => w j*(err v u r j)^2)
          (fun j _ => mul_nonneg (pw j) (sq_nonneg _)) (mem_univ i)
        exact le_antisymm (tt.trans (by simpa [E] using fr)) (mul_nonneg (pw i) (sq_nonneg _))
      have t' : r^2*E w u = E w v := by
        rw [E,E,mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rcases mul_eq_zero.mp (t i) with h|h
        · simp [h]
        · rw [sub_eq_zero.mp (sq_eq_zero_iff.mp h)];ring
      simp [t']
    have t := sum_le_sum (s:=univ) fun i _ => a i
    rw [←sum_mul,sum_add_distrib,←mul_sum,←mul_sum] at t
    have m := mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs
      (fun i => r^2*(w i*(u i)^2)-w i*(v i)^2) univ) pe
    rw [sum_sub_distrib,←mul_sum] at m
    apply le_of_mul_le_mul_right _ z
    unfold E at *
    linarith only [fr,t,m]
  obtain ⟨u1,u2⟩ := abs_le.mp v1
  have l : (1-e)*E w u ≤ E z u := by
    rw [E,E,mul_sum]
    exact sum_le_sum fun i _ => by
      rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hz i)).2]) (sq_nonneg _)
  have h : E z u ≤ (1+e)*E w u := ec (fun i => by linarith [(abs_le.mp (hz i)).1]) u
  constructor
  · have z : (1+e)*(1+17*e) ≤ 1+40*e := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg r),
      mul_le_mul_of_nonneg_left u2 (show 0 ≤ 1+e by positivity),mul_le_mul_of_nonneg_right z v0]
  · have z : 1 ≤ (1+40*e)*(1-e)*(1-17*e) := by
      nlinarith [mul_nonneg (sq_nonneg e) pe]
    linarith only [mul_le_mul_of_nonneg_left l (show 0 ≤ (1+40*e)*r^2 by positivity),
      mul_le_mul_of_nonneg_left u1 (show 0 ≤ (1+40*e)*(1-e) by exact mul_nonneg (by positivity) (by linarith)),mul_le_mul_of_nonneg_right z v0]


theorem weighted_pos (pz : ∀ i, 0 ≤ z i) (pu : 0 < E z u)
    (px : ∀ i, 0 ≤ x i) (pa : 0 < a) :
    0 < E (wt x z a) u := by
  have f : ∃ i, 0 < z i*(u i)^2 := by
    by_contra! h
    exact pu.not_ge (sum_nonpos (fun i _ => h i))
  obtain ⟨i,hi⟩ := f
  have g : 0 < x i+a := by linarith [px i]
  have t : 0 < wt x z a i*(u i)^2 := by
    unfold wt;rw [div_mul_eq_mul_div]
    exact div_pos hi g
  exact t.trans_le (single_le_sum (f:=fun j => wt x z a j*(u j)^2)
    (fun j _ => mul_nonneg (wp px pz pa.le j) (sq_nonneg _)) (mem_univ i))

theorem scale_base (pw : ∀ i, 0 ≤ w i)
    (h0 : x 0 = 0) (l : ∀ i, i ≠ 0 → 1 ≤ x i)
    (pu : u 0 = 1) (pv : v 0 = 1) (pa : 0 < a) (ua : a ≤ 1)
    (pe : 0 ≤ e) (se : e ≤ 1/100)
    (z : w 0 = 0 → matchE (wt x w 0) v u e 1)
    (nz : w 0 ≠ 0 → a*E w v ≤ w 0)
    (sub : 0 < E w u)
    (fit : matchE (wt x w a) v u e r) :
    |r| ≤ 1+40*e ∧ 1 ≤ (1+40*e)*|r| := by
  have px (i) : 0 ≤ x i := by
    by_cases r : i=0
    · simp [r,h0]
    linarith [l i r]
  have wp' := wp px pw pa.le
  have cp := ep wp' v
  have up := weighted_pos pw sub px pa
  have ct : E (wt x w a) (err v u r) ≤ 8*e^2*E (wt x w a) v := by
    unfold matchE at fit
    linarith [mul_nonneg (sq_nonneg e) cp]
  by_cases q : w 0 = 0
  · have bound (i) : wt x w a i ≤ 1*wt x w 0 i ∧ wt x w 0 i ≤ 2*wt x w a i := by
      by_cases h : i=0
      · simp [wt,h,q]
      have v := l i h
      have f : 0 < x i := by linarith
      have g : 0 < x i+a := by linarith
      unfold wt
      rw [one_mul,add_zero,←mul_div_assoc,div_le_div_iff₀ g f,div_le_div_iff₀ f g]
      constructor <;> nlinarith [pw i]
    have w1 : E (wt x w a) (err v u 1) ≤ 8*e^2*E (wt x w a) v := by
      have t := z q
      unfold matchE at t
      linarith only [t,ec (fun i => (bound i).1) (err v u 1),
        mul_le_mul_of_nonneg_left (ec (fun i => (bound i).2) v) (sq_nonneg e)]
    have a1 := step_ratio wp' up pe se w1 ct
    have a2 := step_ratio wp' up pe se ct w1
    rw [abs_one] at a1 a2
    exact ⟨by linarith,by linarith [mul_nonneg pe (abs_nonneg r)]⟩
  have p0 : 0 < w 0 := (pw 0).lt_of_ne (Ne.symm q)
  have major : E (wt x w a) v ≤ 2*(w 0/a) := by
    have c (i) : wt x w a i*(v i)^2 ≤ w i*(v i)^2 + if i=0 then w 0/a else 0 := by
      by_cases i0 : i=0
      · simp [i0,wt,h0,pv];linarith
      rw [if_neg i0,add_zero]
      exact mul_le_mul_of_nonneg_right (div_le_self (pw i) (by linarith [l i i0])) (sq_nonneg _)
    have v1 := sum_le_sum (s:=univ) fun i _ => c i
    rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ _)] at v1
    have v2 : E w v ≤ w 0/a := (le_div_iff₀ pa).mpr (by rw [mul_comm];exact nz q)
    unfold E at *
    linarith
  have k := single_le_sum (f:=fun i => wt x w a i*(err v u r i)^2)
    (fun i _ => mul_nonneg (wp' i) (sq_nonneg _)) (mem_univ (0:Fin (n+1)))
  change _ ≤ E _ _ at k
  simp only [wt,h0,zero_add,err,pv,pu,mul_one] at k
  have v1 : |1-r| ≤ 4*e := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    apply le_of_mul_le_mul_left _ (div_pos p0 pa)
    change _ ≤ 4*e^2*E _ _ at fit
    linarith only [k,fit,mul_le_mul_of_nonneg_left major (sq_nonneg e),
      mul_nonneg (sq_nonneg e) (div_pos p0 pa).le]
  obtain ⟨x1,y1⟩ := abs_le.mp v1
  constructor
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · nlinarith [le_abs_self r,mul_le_mul_of_nonneg_left
      (show 1-4*e ≤ |r| by linarith [le_abs_self r]) pe]

def Cst (e : ℝ) (l : ℕ) := (1+40*e)^(2*(l+1)+1)
theorem scale_all {L : ℕ} (pw : ∀ i, 0 ≤ w i) (pz : ∀ i, 0 ≤ z i)
    (h0 : x 0 = 0) (l : ∀ i, i ≠ 0 → 1 ≤ x i)
    (mx : ∀ i, x i ≤ a*2^L)
    (pa : 0 < a) (ua : a ≤ 1)
    (pe : 0 ≤ e) (se : e ≤ 1/100) (ne : near e w z)
    (p0 : p.eval 0 = 1) (q0 : q.eval 0 = 1)
    (dp : p.natDegree ≤ d) (dq : q.natDegree ≤ d)
    (op : ort x w p d) (oq : ort x z q d)
    (pos : 0 < E z (ev x q)) (nz : w 0 ≠ 0 → a*E w (ev x p) ≤ w 0) :
    E w (ev x p) ≤ Cst e L * E z (ev x q) ∧ E z (ev x q) ≤ Cst e L * E w (ev x p) := by
  let v := ev x p
  let u := ev x q
  have px (i) : 0 ≤ x i := by
    by_cases q : i=0
    · simp [q,h0]
    linarith [l i q]
  have sub : 0 < E w u := by
    have v : E z u ≤ (1+e)*E w u := ec (fun i => by linarith [(abs_le.mp (ne i)).1]) u
    exact pos_of_mul_pos_right (pos.trans_le v) (by positivity)
  let t := fun j : ℕ => a*2^j
  let r := fun j => p.eval (-t j)/q.eval (-t j)
  have pt (j) : 0 < t j := by unfold t;positivity
  have f (j) : matchE (wt x w (t j)) v u e (r j) := by
    refine fit dp dq op oq pw pe se ne (fun i => by linarith [px i,pt j])
      (fun i g => False.elim (by linarith [px i,pt j])) ?_
    exact (div_mul_cancel₀ _ (nonroot dq oq px pz pos (pt j))).symm
  have g : w 0 = 0 → matchE (wt x w 0) v u e 1 := by
    intro z
    refine fit dp dq op oq pw pe se ne (fun i => by simpa using px i) ?_ (by simp [p0,q0])
    intro i w
    by_cases s : i=0
    · rwa [s]
    · linarith [l i s]
  have e1 : 0 < 1+40*e := by positivity
  have all (j : ℕ) : |r j| ≤ (1+40*e)^(j+1) ∧ 1 ≤ (1+40*e)^(j+1)*|r j| := by
    induction j with
    | zero =>
      have h := f 0
      rw [show t 0 = a by simp [t]] at h
      rw [zero_add,pow_one]
      exact scale_base pw h0 l (by simp [u,ev,h0,q0]) (by simp [v,ev,h0,p0]) pa ua pe se g nz sub h
    | succ j ih =>
      have z : t (j+1) = 2*t j := by unfold t;rw [pow_succ];ring
      have k := shift (pt j).le (show t j ≤ t (j+1) by linarith [pt j]) z.le px pw (f j)
      have ww := wp px pw (pt (j+1)).le
      have a := weighted_pos pw sub px (pt (j+1))
      have m := f (j+1)
      unfold matchE at m
      have b := m.trans (show 4*e^2*E (wt x w (t (j+1))) v ≤ 8*e^2*E (wt x w (t (j+1))) v by
        linarith [mul_nonneg (sq_nonneg e) (ep ww v)])
      have c := step_ratio ww a pe se k b
      have d := step_ratio ww a pe se b k
      rw [pow_succ _ (j+1)]
      exact ⟨by nlinarith only [c,mul_le_mul_of_nonneg_left ih.1 e1.le,mul_nonneg pe (abs_nonneg (r j))],
        by linarith only [ih.2,mul_le_mul_of_nonneg_left d (pow_nonneg e1.le (j+1)),
          mul_nonneg (mul_nonneg (pow_nonneg e1.le (j+1)) pe) (abs_nonneg (r (j+1)))]⟩
  have sub1 (i) : w i ≤ (2*t L)*wt x w (t L) i := by
    have u : x i ≤ t L := mx i
    rw [wt,←mul_div_assoc,le_div_iff₀ (by linarith [px i,pt L])]
    nlinarith [pw i]
  have sub2 (i) : wt x w (t L) i ≤ (1/t L)*w i := by
    rw [wt,div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_left (pw i) (pt L) (by linarith [px i])
  have endFit : E w (err v u (r L)) ≤ 8*e^2*E w v := by
    have c := f L
    unfold matchE at c
    calc
      _ ≤ (2*t L)*E (wt x w (t L)) (err v u (r L)) := ec sub1 _
      _ ≤ (2*t L)*(4*e^2*((1/t L)*E w v)) := mul_le_mul_of_nonneg_left
        (c.trans (mul_le_mul_of_nonneg_left (ec sub2 v) (by positivity))) (by linarith [pt L])
      _ = _ := by have := pt L;field_simp;ring
  obtain ⟨a1,a2⟩ := adapt pw ne pe se endFit
  obtain ⟨v1,v2⟩ := all L
  have u1 := pow_le_pow_left₀ (abs_nonneg _) v1 2
  have u2 := pow_le_pow_left₀ (by norm_num) v2 2
  rw [sq_abs,←pow_mul,Nat.mul_comm] at u1
  rw [one_pow,mul_pow,sq_abs,←pow_mul,Nat.mul_comm] at u2
  rw [Cst,pow_succ]
  exact ⟨a2.trans (by
    change _ ≤ _ * E z u
    linarith only [mul_le_mul_of_nonneg_right u1 (mul_nonneg e1.le (ep pz u))]),
    by linarith only [mul_le_mul_of_nonneg_right u2 (ep pz u),
      mul_le_mul_of_nonneg_left a1 (pow_nonneg e1.le (2*(L+1)))]⟩
end
end CradleScale

theorem cradle_dyadic_polynomial_stability{n d L : ℕ} {x w z : Fin (n+1) → ℝ}
    {p q : Polynomial ℝ} {a e : ℝ}
    (pw : ∀ i, 0 ≤ w i) (pz : ∀ i, 0 ≤ z i)
    (h0 : x 0 = 0) (l : ∀ i, i ≠ 0 → 1 ≤ x i)
    (mx : ∀ i, x i ≤ a*2^L) (pa : 0 < a) (ua : a ≤ 1)
    (pe : 0 ≤ e) (se : e ≤ 1/100) (ne : CradleScale.near e w z)
    (p0 : p.eval 0 = 1) (q0 : q.eval 0 = 1)
    (dp : p.natDegree ≤ d) (dq : q.natDegree ≤ d)
    (op : CradleScale.ort x w p d) (oq : CradleScale.ort x z q d)
    (pos : 0 < CradleScale.E z (CradleScale.ev x q))
    (nz : w 0 ≠ 0 → a*CradleScale.E w (CradleScale.ev x p) ≤ w 0) :
    CradleScale.E w (CradleScale.ev x p) ≤
      CradleScale.Cst e L * CradleScale.E z (CradleScale.ev x q) ∧
    CradleScale.E z (CradleScale.ev x q) ≤
      CradleScale.Cst e L * CradleScale.E w (CradleScale.ev x p) := by
  exact CradleScale.scale_all pw pz h0 l mx pa ua pe se ne p0 q0 dp dq op oq pos nz
