import AFTD.Prelude
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.CradleGridProjection
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# cradle_log_norm_first_variation

Topic: classical_mechanics   Node: 63150276fba6

Provenance: original. Related work: AFTD analysis of OP-3551, inspired by arXiv:2008.01685, Sections III–V. Refines the estimate in cradle_dyadic_polynomial_stability by isolating the signed first variation for an arbitrary degree on a finite grid.

Let n,d,L be natural numbers, x,w,z real lists indexed by Fin(n+1), p,q,K real polynomials, e,t real. Suppose x is injective with x₀=0, xᵢ≥1 for i≠0, w≥0, 0≤e≤1/100 and |wᵢ−zᵢ|≤ewᵢ. Both p,q have degree at most d and value one at zero. They are orthogonal to every polynomial of degree below d in w and z respectively, with positive squared norms N=∑wᵢp(xᵢ)² and M=∑zᵢq(xᵢ)². Let K be zero or of degree below d and suppose ∑wᵢf(xᵢ)K(xᵢ)=f(0) for every f of degree below d. Assume 0<t≤1, xᵢ≤t·2^L for all i, and tN≤w₀ if w₀≠0. Then log(M/N) differs from (∑zᵢp(xᵢ)²−N)/N + 2∑(zᵢ−wᵢ)p(xᵢ)K(xᵢ) in absolute value by at most 256(L+1)e².
-/

namespace CradleDrift
open Finset Polynomial CradleScale
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2000000
variable {n d L : ℕ} {x w z : Vec n} {p q l : ℝ[X]} {e a b t : ℝ}

def ratio (p q : ℝ[X]) (a : ℝ) := p.eval (-a) / q.eval (-a)
def lin (p l : ℝ[X]) (a : ℝ) := l.eval (-a) / p.eval (-a)
def change (p q : ℝ[X]) (a : ℝ) := p-C (ratio p q a)*q
def remP (p q l : ℝ[X]) (a : ℝ) := change p q a - l + C (lin p l a)*p

structure Data (x w z : Vec n) (p q l : ℝ[X]) (d : ℕ) (e : ℝ) : Prop where
  px : ∀ i, 0 ≤ x i
  pw : ∀ i, 0 ≤ w i
  pe : 0 ≤ e
  se : e ≤ 1/100
  ne : near e w z
  dp : p.natDegree ≤ d
  dq : q.natDegree ≤ d
  dl : l=0 ∨ l.natDegree < d
  p0 : p.eval 0 = 1
  q0 : q.eval 0 = 1
  op : ort x w p d
  oq : ort x z q d
  pp : 0 < E w (ev x p)
  pq : 0 < E z (ev x q)
  projL : ∀ f : ℝ[X], (f=0 ∨ f.natDegree < d) →
    proj x w l f = ∑ i, (z i-w i)*p.eval (x i)*f.eval (x i)

variable (h : Data x w z p q l d e)
include h

theorem pz (i) : 0 ≤ z i := by
  linarith only [(abs_le.mp (h.ne i)).2,h.pw i,mul_le_mul_of_nonneg_right h.se (h.pw i)]

theorem nonp (ha : 0 ≤ a) : p.eval (-a) ≠ 0 := by
  rcases ha.eq_or_lt with o|o
  · simp [←o,h.p0]
  exact nonroot h.dp h.op h.px h.pw h.pp o

theorem nonq (ha : 0 ≤ a) : q.eval (-a) ≠ 0 := by
  rcases ha.eq_or_lt with o|o
  · simp [←o,h.q0]
  exact nonroot h.dq h.oq h.px (pz h) h.pq o

theorem nonratio (ha : 0 ≤ a) : ratio p q a ≠ 0 := div_ne_zero (nonp h ha) (nonq h ha)

theorem dP : (change p q a).natDegree ≤ d :=
  (natDegree_sub_le _ _).trans (max_le h.dp ((natDegree_C_mul_le _ _).trans h.dq))

theorem dR : (remP p q l a).natDegree ≤ d := by
  have dl : l.natDegree ≤ d := by rcases h.dl with r|r; simp [r];exact r.le
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le (dP h) dl)) ((natDegree_C_mul_le _ _).trans h.dp))

theorem Pzero (ha : 0 ≤ a) : (change p q a).eval (-a) = 0 := by
  simp [change,ratio,nonq h ha]

theorem Rzero (ha : 0 ≤ a) : (remP p q l a).eval (-a) = 0 := by
  simp [remP,Pzero h ha,lin,nonp h ha]

theorem error1 (ha : 0 ≤ a) (za : ∀ i, x i + a = 0 → w i = 0) :
    E (CradleScale.wt x w a) (ev x (change p q a)) ≤ 4*e^2*E (CradleScale.wt x w a) (ev x p) := by
  have u := fit h.dp h.dq h.op h.oq h.pw h.pe h.se h.ne
    (fun i => add_nonneg (h.px i) ha) za
    (show p.eval (-a)=ratio p q a*q.eval (-a) from (div_mul_cancel₀ _ (nonq h ha)).symm)
  have id : ev x (change p q a)=err (ev x p) (ev x q) (ratio p q a) := by
    funext i
    simp only [err,ev,change,eval_sub,eval_mul,eval_C]
  rw [id]
  exact u

theorem error2 (ha : 0 ≤ a) (za : ∀ i, x i + a = 0 → w i = 0) :
    E (CradleScale.wt x w a) (ev x (remP p q l a)) ≤ 4*e^4*E (CradleScale.wt x w a) (ev x p) := by
  obtain ⟨f,hf,eq⟩ := vanish (dR h) (Rzero h ha)
  have id : proj x w (remP p q l a) f =
      ∑ i, (w i-z i)*(change p q a).eval (x i)*f.eval (x i) := by
    calc
      _ = (1+lin p l a)*proj x w p f - ratio p q a*proj x z q f - proj x w l f +
          ((∑ i, (z i-w i)*p.eval (x i)*f.eval (x i)) +
          ∑ i, (w i-z i)*(change p q a).eval (x i)*f.eval (x i)) := by
        unfold proj
        rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        simp only [remP,change,eval_add,eval_sub,eval_mul,eval_C]
        ring
      _ = _ := by rw [ort_zero h.op f hf,ort_zero h.oq f hf,h.projL _ hf];ring
  have ub (i) :
      CradleScale.wt x w a i * ((remP p q l a).eval (x i))^2 ≤
        e^2 * (CradleScale.wt x w a i*((change p q a).eval (x i))^2) +
        2*(w i*(remP p q l a).eval (x i)*f.eval (x i) -
          (w i-z i)*(change p q a).eval (x i)*f.eval (x i)) := by
    let u := (change p q a).eval (x i)
    let v := (remP p q l a).eval (x i)
    have h1 : 2*((w i-z i)*u*v) ≤ w i*v^2 + e^2*(w i*u^2) := by
      have b : (w i-z i)*u*v ≤ e*w i*|u| * |v| := by
        apply (le_abs_self _).trans
        rw [abs_mul,abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (h.ne i) (abs_nonneg _)) (abs_nonneg _)
      have g := mul_nonneg (h.pw i) (sq_nonneg (e*|u|-|v|))
      rw [sub_sq,mul_pow,sq_abs,sq_abs] at g
      linarith only [b,g]
    rcases (add_nonneg (h.px i) ha).eq_or_lt with r|r
    · have m := za i r.symm
      have t := h.ne i
      rw [m] at t
      have a : z i=0 := by simpa using t
      simp [CradleScale.wt,m,a]
    unfold u v at h1
    rw [eq] at h1 ⊢
    unfold CradleScale.wt
    field_simp
    linarith only [h1]
  have b := sum_le_sum (s:=univ) fun i _ => ub i
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_sub_distrib,←id,proj,sub_self,mul_zero,add_zero] at b
  have k := mul_le_mul_of_nonneg_left (error1 h ha za) (sq_nonneg e)
  simp only [E,ev] at k ⊢
  linarith only [k,b]
end
end CradleDrift

namespace CradleDrift
open Finset Polynomial CradleScale
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2000000
variable {n d L : ℕ} {x w z : Vec n} {p q l : ℝ[X]} {e a b t : ℝ}

theorem taylor {x c : ℝ} (pc : 0 ≤ c) (sc : c ≤ 1/2) (u : |x-1| ≤ c) :
    |Real.log x-(x-1)| ≤ 2*c^2 := by
  have w : |1-x| ≤ c := by rwa [abs_sub_comm]
  have s := Real.abs_log_sub_add_sum_range_le (show |1-x| < 1 by linarith) 1
  norm_num [sub_sub_cancel] at s
  rw [show Real.log x - (x-1) = 1-x+Real.log x by ring]
  refine s.trans ?_
  rw [div_le_iff₀ (by linarith)]
  linarith only [pow_le_pow_left₀ (abs_nonneg _) w 2,sq_abs (1-x),
    mul_le_mul_of_nonneg_left (show |1-x| ≤ 1/2 by linarith) (sq_nonneg c)]

def drift (p q l : ℝ[X]) (a : ℝ) := Real.log (ratio p q a) - lin p l a
def liftOK (x w : Vec n) (p : ℝ[X]) (d : ℕ) (a b : ℝ) :=
    ∀ f : ℝ[X], f.natDegree ≤ d → ∀ u : ℝ, 0 ≤ u →
      E (CradleScale.wt x w a) (ev x f) ≤ 4*u^2*E (CradleScale.wt x w a) (ev x p) →
      |f.eval (-b)/p.eval (-b)| ≤ 4*u

variable (h : Data x w z p q l d e)
include h

theorem extremal (pb : 0 < b) (f : ℝ[X]) (df : f.natDegree ≤ d) :
    (f.eval (-b)/p.eval (-b))^2 * E (CradleScale.wt x w b) (ev x p) ≤ E (CradleScale.wt x w b) (ev x f) := by
  let r := f.eval (-b)/p.eval (-b)
  have er : f.eval (-b)=r*p.eval (-b) := (div_mul_cancel₀ _ (nonp h pb.le)).symm
  obtain ⟨u,du,eq⟩ := vanish (p:=f-C r*p) (a:=b) (d:=d)
    ((natDegree_sub_le _ _).trans (max_le df ((natDegree_C_mul_le _ _).trans h.dp)))
    (by rw [eval_sub,eval_mul,eval_C,er,sub_self])
  change r^2*_ ≤ _
  rw [←add_zero (r^2*_)]
  nth_rw 1 [←mul_zero (2*r)]
  rw [←ort_zero h.op u du,proj,E,E,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have g : 0 < x i+b := add_pos_of_nonneg_of_pos (h.px i) pb
  have k := eq (x i)
  rw [eval_sub,eval_mul,eval_C] at k
  unfold ev CradleScale.wt
  field_simp
  linarith only [mul_nonneg (h.pw i) (sq_nonneg (f.eval (x i)-r*p.eval (x i))),
    congrArg (fun a : ℝ => 2*r*w i*p.eval (x i)*a) k]

theorem lift_right (ha : 0 ≤ a) (za : ∀ i, x i+a = 0 → w i=0)
    (pb : 0 < b) (ab : a ≤ b) (t : ∀ i, x i+b ≤ 2*(x i+a) ∨ w i=0) :
    liftOK x w p d a b := by
  intro f df u pu est
  have v (i) : CradleScale.wt x w b i ≤ 1*CradleScale.wt x w a i ∧ CradleScale.wt x w a i ≤ 2*CradleScale.wt x w b i := by
    by_cases m : w i=0
    · simp [CradleScale.wt,m]
    have g : 0 < x i+a := lt_of_le_of_ne (add_nonneg (h.px _) ha)
      (fun e => m (za i e.symm))
    unfold CradleScale.wt
    rw [one_mul]
    refine ⟨div_le_div_of_nonneg_left (h.pw i) g (by linarith),?_⟩
    rw [←mul_div_assoc,div_le_div_iff₀ g (by linarith)]
    linarith only [mul_le_mul_of_nonneg_left ((t i).resolve_right m) (h.pw i)]
  have pw := weighted_pos h.pw h.pp h.px pb
  have z := ec (fun i => (v i).1) (ev x f)
  have r := ec (fun i => (v i).2) (ev x p)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply le_of_mul_le_mul_right _ pw
  linarith only [extremal h pb f df,z,est,mul_le_mul_of_nonneg_left r (sq_nonneg u),
    mul_nonneg (sq_nonneg u) pw.le]

theorem lift_atom (h0 : x 0=0) (fl : ∀ i, i≠0 → 1 ≤ x i)
    (pt : 0<t) (nz : w 0 ≠ 0) (base : t*E w (ev x p) ≤ w 0) :
    liftOK x w p d t 0 := by
  intro f _ u pu est
  have b : E (CradleScale.wt x w t) (ev x p) ≤ w 0/t + E w (ev x p) := by
    rw [E,E]
    rw [←sum_erase_add _ _ (mem_univ 0)]
    rw [show CradleScale.wt x w t 0*(ev x p 0)^2 = w 0/t by simp [CradleScale.wt,h0,ev,h.p0],add_comm]
    apply add_le_add_right
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
      (erase_subset 0 _) (fun i _ _ => mul_nonneg (h.pw _) (sq_nonneg _)))
    intro i hi
    exact mul_le_mul_of_nonneg_right
      (div_le_self (h.pw i) (by linarith [fl i (mem_erase.mp hi).1])) (sq_nonneg _)
  have g := single_le_sum (f:=fun i => CradleScale.wt x w t i*(ev x f i)^2)
    (fun i _ => mul_nonneg (CradleScale.wp h.px h.pw pt.le i) (sq_nonneg _)) (mem_univ 0)
  have g1 : w 0/t*(f.eval 0)^2 ≤ 4*u^2*(w 0/t + E w (ev x p)) := by
    simpa only [ev,CradleScale.wt,h0,zero_add] using
      (g.trans (est.trans (mul_le_mul_of_nonneg_left b (by positivity))))
  rw [neg_zero,h.p0,div_one]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ (div_pos (lt_of_le_of_ne (h.pw _) (Ne.symm nz)) pt)
  have y : E w (ev x p) ≤ w 0/t := (le_div_iff₀ pt).mpr (by linarith)
  linarith only [g1,mul_le_mul_of_nonneg_left y (sq_nonneg u),
    mul_nonneg (sq_nonneg u) (div_nonneg (h.pw 0) pt.le)]

theorem step (ha : 0 ≤ a) (za : ∀ i, x i+a=0 → w i=0) (hb : 0 ≤ b)
    (v : liftOK x w p d a b) :
    |drift p q l b - drift p q l a| ≤ 36*e^2 := by
  let r := ratio p q a / ratio p q b
  have m := v (change p q a) (dP h) e h.pe (error1 h ha za)
  have n := v (remP p q l a) (dR h) (e^2) (sq_nonneg _) (by
    rw [←pow_mul];exact error2 h ha za)
  have z : (change p q a).eval (-b)/p.eval (-b) = 1-r := by
    unfold r change
    rw [eval_sub,eval_mul,eval_C]
    unfold ratio
    have np := nonp h hb
    have nq := nonq h hb
    have na := nonq h ha
    field_simp
    <;> ring
  rw [z,←neg_sub,abs_neg] at m
  have v : (remP p q l a).eval (-b)/p.eval (-b) = 1-r-lin p l b+lin p l a := by
    rw [remP,eval_add,eval_sub,eval_mul,eval_C,add_div,sub_div,z,
      mul_div_cancel_right₀ _ (nonp h hb)]
    rfl
  rw [v] at n
  have g := taylor (show 0 ≤ 4*e by linarith [h.pe]) (by linarith [h.se]) m
  have c : Real.log r = Real.log (ratio p q a)-Real.log (ratio p q b) :=
    Real.log_div (nonratio h ha) (nonratio h hb)
  unfold drift
  rw [c] at g
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp g).1,(abs_le.mp g).2,(abs_le.mp n).1,(abs_le.mp n).2]

theorem all_steps (h0 : x 0=0) (fl : ∀ i, i≠0 → 1 ≤ x i)
    (pt : 0<t) (ut : t≤1) (base : w 0 ≠ 0 → t*E w (ev x p) ≤ w 0) (L : ℕ) :
    |drift p q l (t*2^L) - drift p q l 0| ≤ 36*((L:ℝ)+1)*e^2 := by
  have za {a : ℝ} (pa : 0<a) (i) (g : x i+a=0) : w i=0 := by linarith [h.px i]
  induction L with
  | zero =>
    simp only [pow_zero,mul_one,Nat.cast_zero,zero_add,mul_one]
    by_cases nz : w 0 = 0
    · have z0 (i) (g : x i+0=0) : w i=0 := by
        by_cases b : i=0
        · rwa [b]
        linarith [fl i b]
      exact step h le_rfl z0 pt.le (lift_right h le_rfl z0 pt pt.le (fun i => by
        by_cases b : i=0
        · right;rwa [b]
        left;linarith [fl i b]))
    rw [abs_sub_comm]
    exact step h pt.le (za pt) le_rfl (lift_atom h h0 fl pt nz (base nz))
  | succ L ih =>
    let a := t*2^L
    have pa : 0<a := by unfold a;positivity
    have pb : 0<t*2^(L+1) := by positivity
    have g : t*2^(L+1) = 2*a := by unfold a;ring
    have s := step h pa.le (za pa) pb.le (lift_right h pa.le (za pa) pb
      (by linarith) (fun i => .inl (by linarith [h.px i])))
    refine (abs_sub_le _ (drift p q l a) _).trans ?_
    push_cast
    unfold a at *
    linarith
end
end CradleDrift

namespace CradleDrift
open Finset Polynomial CradleScale
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2000000
variable {n d L : ℕ} {x w z : Vec n} {p q l : ℝ[X]} {e a b t : ℝ}

theorem top_bound {f : ℝ[X]} {u : ℝ}
    (pw : ∀ i, 0 ≤ w i) (px : ∀ i, 0 ≤ x i)
    (pa : 0 < a) (mx : ∀ i, x i ≤ a)
    (b : E (CradleScale.wt x w a) (ev x f) ≤ 4*u^2*E (CradleScale.wt x w a) (ev x p)) :
    E w (ev x f) ≤ 8*u^2*E w (ev x p) := by
  have lo (i) : w i ≤ 2*a*CradleScale.wt x w a i := by
    unfold CradleScale.wt
    rw [←mul_div_assoc,le_div_iff₀ (add_pos_of_nonneg_of_pos (px i) pa)]
    linarith only [mul_le_mul_of_nonneg_left (mx i) (pw i)]
  have hi (i) : CradleScale.wt x w a i ≤ a⁻¹*w i := by
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (pw i) pa (le_add_of_nonneg_left (px i))
  refine (ec lo _).trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans ?_)
  have v := mul_le_mul_of_nonneg_left (ec hi (ev x p)) (show 0 ≤ 2*a*(4*u^2) by positivity)
  refine le_trans (le_of_eq (by ring)) (v.trans (le_of_eq ?_))
  field_simp
  <;> ring

theorem inner (pw : ∀ i, 0 ≤ w i) (f g : ℝ[X]) :
    |proj x w f g|^2 ≤ E w (ev x f)*E w (ev x g) := by
  have h := sum_mul_sq_le_sq_mul_sq univ
    (fun i => Real.sqrt (w i)*f.eval (x i)) (fun i => Real.sqrt (w i)*g.eval (x i))
  simp only [mul_pow,Real.sq_sqrt (pw _)] at h
  have t (i) : Real.sqrt (w i)*f.eval (x i)*(Real.sqrt (w i)*g.eval (x i)) =
      w i*f.eval (x i)*g.eval (x i) := by
    linear_combination f.eval (x i)*g.eval (x i)*Real.sq_sqrt (pw i)
  simp only [t] at h
  rw [sq_abs]
  exact h

theorem bound_proj {u : ℝ} (pw : ∀ i, 0 ≤ w i) (pu : 0 ≤ u)
    (f g : ℝ[X]) (h : E w (ev x g) ≤ 8*u^2*E w (ev x f)) :
    |proj x w f g| ≤ 3*u*E w (ev x f) := by
  have p := CradleScale.ep pw (ev x f)
  apply le_of_sq_le_sq _ (by positivity)
  refine (CradleDrift.inner pw _ _).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h p,mul_nonneg (sq_nonneg u) (sq_nonneg (E w (ev x f)))]

variable (h : Data x w z p q l d e)
include h

theorem Sbound :
    |E z (ev x p) - E w (ev x p)| ≤ e*E w (ev x p) := by
  rw [E,E,←sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i _ => by
    rw [←sub_mul,abs_mul,abs_of_nonneg (sq_nonneg (ev x p i)),abs_sub_comm,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.ne i) (sq_nonneg _)

theorem expand_top (pa : 0 < a) (mx : ∀ i, x i ≤ a) :
    |ratio p q a ^ 2 * E z (ev x q) - E z (ev x p) +
      2*proj x w p (change p q a)| ≤ 25*e^2*E w (ev x p) := by
  have za (i) (g : x i+a=0) : w i=0 := by linarith [h.px i]
  have t := top_bound h.pw h.px pa mx (error1 h pa.le za)
  let r := ratio p q a
  let v := change p q a
  have ub (i) :
      |r^2*(z i*q.eval (x i)^2) - z i*p.eval (x i)^2 + 2*(w i*p.eval (x i)*v.eval (x i))| ≤
        e^2*(w i*p.eval (x i)^2)+3*(w i*v.eval (x i)^2) := by
    let P := p.eval (x i)
    let V := v.eval (x i)
    have pv : r*q.eval (x i) = P - V := by
      unfold P V v change r
      rw [eval_sub,eval_mul,eval_C];ring
    have k : |(w i-z i)*P*V| ≤ e*w i*|P| * |V| := by
      rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (h.ne i) (abs_nonneg _)) (abs_nonneg _)
    have u := mul_nonneg (h.pw i) (sq_nonneg (e*|P|-|V|))
    rw [sub_sq,mul_pow,sq_abs,sq_abs] at u
    have g : z i ≤ 2*w i := by
      linarith only [(abs_le.mp (h.ne i)).1,h.pw i,mul_le_mul_of_nonneg_right h.se (h.pw i)]
    have eq : r^2*(z i*q.eval (x i)^2) = z i*(P-V)^2 := by rw [←pv];ring
    rw [eq,abs_le]
    change -(e^2*(w i*P^2)+3*(w i*V^2)) ≤ z i*(P-V)^2-z i*P^2+2*(w i*P*V) ∧
      z i*(P-V)^2-z i*P^2+2*(w i*P*V) ≤ e^2*(w i*P^2)+3*(w i*V^2)
    constructor <;> linarith only [(abs_le.mp k).1,(abs_le.mp k).2,u,
      mul_nonneg (pz h i) (sq_nonneg V),mul_le_mul_of_nonneg_right g (sq_nonneg V),
      mul_nonneg (h.pw i) (sq_nonneg V)]
  unfold E ev proj
  rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => ub i)).trans ?_)
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  unfold E ev at t
  unfold v
  linarith only [t]

theorem last (pa : 0 < a) (mx : ∀ i, x i ≤ a) :
    |Real.log (E z (ev x q)/E w (ev x p)) -
      (E z (ev x p)-E w (ev x p))/E w (ev x p) + 2*drift p q l a| ≤ 160*e^2 := by
  let N := E w (ev x p)
  let M := E z (ev x q)
  let U := (ratio p q a)^2 * M
  let H := proj x w p (change p q a)
  let A := E z (ev x p)
  have pp : 0 < N := h.pp
  have pe := h.pe
  have za (i) (g : x i+a=0) : w i=0 := by linarith [h.px i]
  have b1 : |H| ≤ 3*e*N := bound_proj h.pw h.pe _ _ (top_bound h.pw h.px pa mx (error1 h pa.le za))
  have b2 : |H + lin p l a*N| ≤ 3*e^2*N := by
    have id : H + lin p l a*N = proj x w p (remP p q l a) := by
      have g := ort_zero h.op l h.dl
      rw [show H + lin p l a*N = H - proj x w p l + lin p l a*N by rw [g];ring]
      unfold H N proj E ev
      rw [←sum_sub_distrib,mul_sum,←sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [remP,eval_add,eval_sub,eval_mul,eval_C];ring
    rw [id]
    exact bound_proj h.pw (sq_nonneg e) _ _ (top_bound h.pw h.px pa mx (by
      rw [←pow_mul];exact error2 h pa.le za))
  have b3 : |U-A+2*H| ≤ 25*e^2*N := expand_top h pa mx
  have b4 : |A-N| ≤ e*N := Sbound h
  have ub : |U/N-1| ≤ 8*e := by
    rw [abs_le]
    have small := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.se pe) pp.le
    rw [le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ pp,div_le_iff₀ pp]
    constructor <;> linarith only [small,(abs_le.mp b1).1,(abs_le.mp b1).2,(abs_le.mp b3).1,
      (abs_le.mp b3).2,(abs_le.mp b4).1,(abs_le.mp b4).2,mul_nonneg pe pp.le]
  have k := taylor (by positivity) (by linarith [h.se]) ub
  have f : Real.log (U/N) = 2*Real.log (ratio p q a)+Real.log (M/N) := by
    unfold U
    rw [mul_div_assoc,Real.log_mul (pow_ne_zero 2 (nonratio h pa.le))
      (div_ne_zero h.pq.ne' pp.ne'),Real.log_pow];norm_num [M]
  rw [f] at k
  change |Real.log (M/N)-(A-N)/N+2*(Real.log (ratio p q a)-lin p l a)| ≤ 160*e^2
  rw [abs_le]
  have t := mul_le_mul_of_nonneg_right (abs_le.mp k).1 pp.le
  have u := mul_le_mul_of_nonneg_right (abs_le.mp k).2 pp.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ pp.ne'] at u
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ pp.ne'] at t
  constructor <;> apply le_of_mul_le_mul_right _ pp <;>
    simp only [add_mul,sub_mul,div_mul_cancel₀ _ pp.ne'] <;>
    linarith only [t,u,(abs_le.mp b2).1,(abs_le.mp b2).2,(abs_le.mp b3).1,
      (abs_le.mp b3).2,mul_nonneg (sq_nonneg e) pp.le]
end
end CradleDrift

open Polynomial CradleScale Finset

theorem cradle_log_norm_first_variation {n d L : ℕ} {x w z : Fin (n+1) → ℝ}
    {p q K : Polynomial ℝ} {e t : ℝ}
    (inj : Function.Injective x) (h0 : x 0=0) (fl : ∀ i, i≠0 → 1 ≤ x i)
    (pw : ∀ i, 0 ≤ w i) (pe : 0 ≤ e) (se : e ≤ 1/100)
    (ne : CradleScale.near e w z)
    (dp : p.natDegree ≤ d) (dq : q.natDegree ≤ d)
    (p0 : p.eval 0 = 1) (q0 : q.eval 0 = 1)
    (op : CradleScale.ort x w p d) (oq : CradleScale.ort x z q d)
    (pp : 0 < CradleScale.E w (CradleScale.ev x p))
    (pq : 0 < CradleScale.E z (CradleScale.ev x q))
    (dk : K=0 ∨ K.natDegree < d)
    (ker : ∀ f : Polynomial ℝ, f.natDegree < d → CradleScale.proj x w f K = f.eval 0)
    (pt : 0<t) (ut : t≤1) (mx : ∀ i, x i ≤ t*2^L)
    (base : w 0 ≠ 0 → t*CradleScale.E w (CradleScale.ev x p) ≤ w 0) :
    let N := CradleScale.E w (CradleScale.ev x p)
    |Real.log (CradleScale.E z (CradleScale.ev x q)/N) -
      ((CradleScale.E z (CradleScale.ev x p) - N)/N +
        2*∑ i, (z i-w i)*p.eval (x i)*K.eval (x i))| ≤ 256*((L:ℝ)+1)*e^2 := by
  let v := fun i => (z i-w i)*p.eval (x i)/w i
  let g := Lagrange.interpolate univ x v
  have eq (i) : w i*g.eval (x i)=(z i-w i)*p.eval (x i) := by
    have y : g.eval (x i) = v i := Lagrange.eval_interpolate_at_node _ inj.injOn (mem_univ i)
    rw [y]
    by_cases h : w i=0
    · have h1 := ne i
      rw [h] at h1
      have h2 : z i=0 := by simpa using h1
      simp [h,h2]
    exact mul_div_cancel₀ _ h
  obtain ⟨l,dl,ol⟩ := cradle_grid_projection (d:=d) x w pw g
  have px (i) : 0 ≤ x i := by
    by_cases h : i=0
    · simp [h,h0]
    linarith [fl i h]
  have pr (f : ℝ[X]) (df : f=0 ∨ f.natDegree < d) :
      proj x w l f = ∑ i, (z i-w i)*p.eval (x i)*f.eval (x i) := by
    have t := ort_zero ol f df
    rw [show proj x w l f = proj x w g f - proj x w (g-l) f by
      rw [proj,proj,proj,←sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [eval_sub];ring,t,sub_zero]
    exact sum_congr rfl fun i _ => by rw [eq]
  have data : CradleDrift.Data x w z p q l d e :=
    ⟨px,pw,pe,se,ne,dp,dq,dl,p0,q0,op,oq,pp,pq,pr⟩
  have h := CradleDrift.all_steps data h0 fl pt ut base L
  have h1 := CradleDrift.last data (by positivity) mx
  have f : CradleDrift.drift p q l 0 =
      -(∑ i, (z i-w i)*p.eval (x i)*K.eval (x i)) := by
    rw [←pr K dk]
    have k : proj x w l K = l.eval 0 := by
      rcases dl with d|d
      · simp [d,proj]
      exact ker l d
    simp [k,CradleDrift.drift,CradleDrift.ratio,CradleDrift.lin,p0,q0]
  rw [f] at h
  dsimp only
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,
    (abs_le.mp h1).1,(abs_le.mp h1).2,sq_nonneg e,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (sq_nonneg e)]
