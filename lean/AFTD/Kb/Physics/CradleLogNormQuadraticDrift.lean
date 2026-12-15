import AFTD.Prelude
import AFTD.Kb.Physics.CradleLogNormFirstVariation
import AFTD.Kb.Physics.CradleLogCubicError
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# cradle_log_norm_quadratic_drift

Topic: classical_mechanics   Node: bd5c47fa7771

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Suppose finite real grids and polynomials satisfy CradleDrift.Data x w z p q l d e. Thus x,w are nonnegative, |z−w|≤e w for 0≤e≤1/100, p,q have degree at most d and value one at zero, are orthogonal to lower degrees for w,z respectively and have positive squared norms. The polynomial l vanishes or has lower degree and its w pairing with each lower polynomial f equals ∑(z−w)p f evaluated on x. Suppose similarly k vanishes or has lower degree and its w pairing with f equals ∑(z−w)l f. Let x₀=0, all other xᵢ≥1, all xᵢ≤t·2ᴸ, 0<t≤1, and tN≤w₀ whenever w₀≠0, for N=∑wp². Then log((∑zq²)/N) differs from ((∑zp²)−N)/N+2l(0)−2k(0)+l(0)² by at most 220e²+328(L+1)e³.
-/

namespace CradleSecond
open CradleDrift Finset Polynomial CradleScale
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2000000
variable {n d L : ℕ} {x w z : Vec n} {p q l k : ℝ[X]} {e a b t : ℝ}

def quad (p l k : ℝ[X]) (a : ℝ) := lin p k a-(lin p l a)^2/2
def drift2 (p q l k : ℝ[X]) (a : ℝ) := drift p q l a + quad p l k a
def tail3 (p q l k : ℝ[X]) (a : ℝ) :=
  remP p q l a+k-C (lin p l a)*l-C (lin p k a-(lin p l a)^2)*p
structure Second (x w z : Vec n) (l k : ℝ[X]) (d : ℕ) : Prop where
  dk : k=0 ∨ k.natDegree < d
  projK : ∀ f : ℝ[X], (f=0 ∨ f.natDegree < d) →
    proj x w k f = ∑ i, (z i-w i)*l.eval (x i)*f.eval (x i)

variable (h : Data x w z p q l d e) (h2 : Second x w z l k d)
include h h2
theorem d3 : (tail3 p q l k a).natDegree ≤ d := by
  have dl : l.natDegree ≤ d := by rcases h.dl with r|r; simp [r];exact r.le
  have dk : k.natDegree ≤ d := by rcases h2.dk with r|r; simp [r];exact r.le
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le (dR h) dk)) ((natDegree_C_mul_le _ _).trans dl)))
    ((natDegree_C_mul_le _ _).trans h.dp))

theorem error3 (ha : 0 ≤ a) (za : ∀ i, x i + a = 0 → w i = 0) :
    E (CradleScale.wt x w a) (ev x (tail3 p q l k a)) ≤
      4*e^6*E (CradleScale.wt x w a) (ev x p) := by
  have zero : (tail3 p q l k a).eval (-a)=0 := by
    rw [tail3,eval_sub,eval_sub,eval_add,eval_mul,eval_mul,eval_C,eval_C,Rzero h ha]
    have np := nonp h ha
    unfold lin
    field_simp
    ring
  obtain ⟨f,hf,eq⟩ := vanish (d3 h h2) zero
  have id : proj x w (tail3 p q l k a) f =
      ∑ i, (w i-z i)*(remP p q l a).eval (x i)*f.eval (x i) := by
    have r : proj x w (tail3 p q l k a) f =
        (1+lin p l a-(lin p k a-(lin p l a)^2))*proj x w p f -
        ratio p q a*proj x z q f - (1+lin p l a)*(proj x w l f -
          ∑ i, (z i-w i)*p.eval (x i)*f.eval (x i)) +
        (proj x w k f - ∑ i, (z i-w i)*l.eval (x i)*f.eval (x i)) +
        ∑ i, (w i-z i)*(remP p q l a).eval (x i)*f.eval (x i) := by
      unfold proj
      rw [←sum_sub_distrib,←sum_sub_distrib,mul_sum,mul_sum,mul_sum,←sum_sub_distrib,
        ←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [tail3,remP,change,eval_add,eval_sub,eval_mul,eval_C]
      ring
    rw [r,ort_zero h.op f hf,ort_zero h.oq f hf,h.projL _ hf,h2.projK _ hf]
    ring
  have ub (i) :
      CradleScale.wt x w a i * ((tail3 p q l k a).eval (x i))^2 ≤
        e^2 * (CradleScale.wt x w a i*((remP p q l a).eval (x i))^2) +
        2*(w i*(tail3 p q l k a).eval (x i)*f.eval (x i) -
          (w i-z i)*(remP p q l a).eval (x i)*f.eval (x i)) := by
    let u := (remP p q l a).eval (x i)
    let v := (tail3 p q l k a).eval (x i)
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
  have k := mul_le_mul_of_nonneg_left (error2 h ha za) (sq_nonneg e)
  simp only [E,ev] at k ⊢
  linarith only [k,b]

theorem step3 (ha : 0 ≤ a) (za : ∀ i, x i+a=0 → w i=0) (hb : 0 ≤ b)
    (v : liftOK x w p d a b) :
    |drift2 p q l k b - drift2 p q l k a| ≤ 164*e^3 := by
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
  rw [z,←neg_sub,abs_neg] at m
  have v' : (remP p q l a).eval (-b)/p.eval (-b) = 1-r-lin p l b+lin p l a := by
    rw [remP,eval_add,eval_sub,eval_mul,eval_C,add_div,sub_div,z,
      mul_div_cancel_right₀ _ (nonp h hb)]
    rfl
  rw [v'] at n
  have o := v (tail3 p q l k a) (d3 h h2) (e^3) (pow_nonneg h.pe _) (by
    rw [←pow_mul];exact error3 h h2 ha za)
  have eval3 : (tail3 p q l k a).eval (-b)/p.eval (-b) =
      1-r-lin p l b+lin p l a+lin p k b-lin p l a*lin p l b-
        (lin p k a-(lin p l a)^2) := by
    rw [tail3,eval_sub,eval_sub,eval_add,eval_mul,eval_mul,eval_C,eval_C,sub_div,sub_div,
      add_div,v',mul_div_cancel_right₀ _ (nonp h hb)]
    unfold lin;ring
  rw [eval3] at o
  have par : |r-1-(lin p l a-lin p l b)| ≤ 4*e^2 := by
    rw [←abs_neg,show -(r-1-(lin p l a-lin p l b))=1-r-lin p l b+lin p l a by ring]
    exact n
  have g := cradle_log_cubic_error h.pe h.se m par
  have c : Real.log r = Real.log (ratio p q a)-Real.log (ratio p q b) :=
    Real.log_div (nonratio h ha) (nonratio h hb)
  unfold drift2 drift quad
  rw [c] at g
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp g).1,(abs_le.mp g).2,(abs_le.mp o).1,(abs_le.mp o).2]

theorem all3 (h0 : x 0=0) (fl : ∀ i, i≠0 → 1 ≤ x i)
    (pt : 0<t) (ut : t≤1) (base : w 0 ≠ 0 → t*E w (ev x p) ≤ w 0) (L : ℕ) :
    |drift2 p q l k (t*2^L) - drift2 p q l k 0| ≤ 164*((L:ℝ)+1)*e^3 := by
  have za {a : ℝ} (pa : 0<a) (i) (g : x i+a=0) : w i=0 := by linarith [h.px i]
  induction L with
  | zero =>
    simp only [pow_zero,mul_one,Nat.cast_zero,zero_add,mul_one]
    by_cases nz : w 0 = 0
    · have z0 (i) (g : x i+0=0) : w i=0 := by
        by_cases b : i=0
        · rwa [b]
        linarith [fl i b]
      exact step3 h h2 le_rfl z0 pt.le (lift_right h le_rfl z0 pt pt.le (fun i => by
        by_cases b : i=0
        · right;rwa [b]
        left;linarith [fl i b]))
    rw [abs_sub_comm]
    exact step3 h h2 pt.le (za pt) le_rfl (lift_atom h h0 fl pt nz (base nz))
  | succ L ih =>
    let a := t*2^L
    have pa : 0<a := by unfold a;positivity
    have pb : 0<t*2^(L+1) := by positivity
    have g : t*2^(L+1) = 2*a := by unfold a;ring
    have s := step3 h h2 pa.le (za pa) pb.le (lift_right h pa.le (za pa) pb
      (by linarith) (fun i => .inl (by linarith [h.px i])))
    refine (abs_sub_le _ (drift2 p q l k a) _).trans ?_
    push_cast
    unfold a at *
    linarith

theorem high (pa : 0 < a) (mx : ∀ i, x i ≤ a) : |quad p l k a| ≤ 30*e^2 := by
  let N := E w (ev x p)
  let H := proj x w p (change p q a)
  let U := proj x w p (remP p q l a)
  let R := proj x w p (tail3 p q l k a)
  have pp : 0 < N := h.pp
  have pe := h.pe
  have za (i) (g : x i+a=0) : w i=0 := by linarith [h.px i]
  have b1 : |H| ≤ 3*e*N := bound_proj h.pw h.pe _ _ (top_bound h.pw h.px pa mx (error1 h pa.le za))
  have b2 : |U| ≤ 3*e^2*N := bound_proj h.pw (sq_nonneg e) _ _ (top_bound h.pw h.px pa mx (by
    rw [←pow_mul];exact error2 h pa.le za))
  have b3 : |R| ≤ 3*e^3*N := bound_proj h.pw (pow_nonneg pe _) _ _ (top_bound h.pw h.px pa mx (by
    rw [←pow_mul];exact error3 h h2 pa.le za))
  have u : U = H + lin p l a*N := by
    rw [show H + lin p l a*N = H - proj x w p l + lin p l a*N by rw [ort_zero h.op l h.dl];ring]
    unfold H U N proj E ev
    rw [←sum_sub_distrib,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [remP,eval_add,eval_sub,eval_mul,eval_C];ring
  have r : R = U - (lin p k a-(lin p l a)^2)*N := by
    rw [show U - (lin p k a-(lin p l a)^2)*N =
        U + proj x w p k - lin p l a*proj x w p l - (lin p k a-(lin p l a)^2)*N by
      rw [ort_zero h.op l h.dl,ort_zero h.op k h2.dk];ring]
    unfold U R N proj E ev
    rw [←sum_add_distrib,mul_sum,mul_sum,←sum_sub_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [tail3,eval_sub,eval_sub,eval_add,eval_mul,eval_mul,eval_C,eval_C];ring
  have b : |lin p l a| ≤ 4*e := by
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_right _ pp <;>
      linarith only [(abs_le.mp b1).1,(abs_le.mp b1).2,(abs_le.mp b2).1,(abs_le.mp b2).2,u,
        mul_nonneg pe pp.le,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.se pe) pp.le]
  have v := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at v
  unfold quad
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ pp <;>
    linarith only [(abs_le.mp b2).1,(abs_le.mp b2).2,(abs_le.mp b3).1,(abs_le.mp b3).2,r,
      mul_nonneg (sq_nonneg (lin p l a)) pp.le,mul_le_mul_of_nonneg_right v pp.le,
      mul_nonneg (sq_nonneg e) pp.le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.se (sq_nonneg e)) pp.le]
end
end CradleSecond

open Polynomial CradleScale Finset
set_option maxHeartbeats 2000000

theorem cradle_log_norm_quadratic_drift {n d L : ℕ} {x w z : Fin (n+1) → ℝ}
    {p q l k : Polynomial ℝ} {e t : ℝ}
    (h : CradleDrift.Data x w z p q l d e)
    (dk : k=0 ∨ k.natDegree < d)
    (projK : ∀ f : Polynomial ℝ, (f=0 ∨ f.natDegree < d) →
      CradleScale.proj x w k f = ∑ i, (z i-w i)*l.eval (x i)*f.eval (x i))
    (h0 : x 0=0) (fl : ∀ i, i≠0 → 1 ≤ x i)
    (pt : 0<t) (ut : t≤1) (mx : ∀ i, x i ≤ t*2^L)
    (base : w 0 ≠ 0 → t*CradleScale.E w (CradleScale.ev x p) ≤ w 0) :
    let N := CradleScale.E w (CradleScale.ev x p)
    |Real.log (CradleScale.E z (CradleScale.ev x q)/N) -
      ((CradleScale.E z (CradleScale.ev x p)-N)/N + 2*l.eval 0 - 2*k.eval 0 + (l.eval 0)^2)| ≤
        220*e^2+328*((L:ℝ)+1)*e^3 := by
  have h2 : CradleSecond.Second x w z l k d := ⟨dk,projK⟩
  have g := CradleSecond.all3 h h2 h0 fl pt ut base L
  have v := CradleSecond.high h h2 (by positivity) mx
  have r := CradleDrift.last h (by positivity) mx
  have f : CradleSecond.drift2 p q l k 0 = -(l.eval 0) + k.eval 0 - (l.eval 0)^2/2 := by
    simp [CradleSecond.drift2,CradleSecond.quad,CradleDrift.drift,CradleDrift.ratio,CradleDrift.lin,h.p0,h.q0]
    ring
  rw [f,CradleSecond.drift2] at g
  dsimp only
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp g).1,(abs_le.mp g).2,(abs_le.mp v).1,
    (abs_le.mp v).2,(abs_le.mp r).1,(abs_le.mp r).2]
