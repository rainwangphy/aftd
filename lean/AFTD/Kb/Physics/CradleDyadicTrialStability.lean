import AFTD.Prelude
import AFTD.Kb.Physics.CradleLogNormFirstVariation
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# cradle_dyadic_trial_stability

Topic: classical_mechanics   Node: a96e59ea03df

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Assume CradleDrift.Data x w z p q l d e as in cradle_log_norm_first_variation, with polynomials p,q of degree at most d normalized at zero and orthogonal for w,z to lower degrees, |z−w|≤e w for 0≤e≤1/100. Suppose x₀=0, w₀>0, other grid points at least one, and 0<t with t∑wp²≤w₀ and xⱼ≤t·2ᴸ. At each a=t·2ʲ for j<L suppose a trial polynomial r of degree at most d satisfies r(−a)=p(−a), |r(−2a)/p(−2a)−1|≤δⱼ. Suppose there is a vector v such that r(x)−v is z-orthogonal to lower degrees and ∑zᵢvᵢ²/(xᵢ+a)≤δⱼ²∑wᵢp(xᵢ)²/(xᵢ+a). Then |log((∑zq²)/(∑wp²))|≤56e+20∑_{j<L}δⱼ.
-/

namespace CradleTrial
open Polynomial CradleScale CradleDrift Finset
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2000000
variable {n d L : ℕ} {x w z : Vec n} {p q l : ℝ[X]} {a b e t u : ℝ}

def Test (x w z : Vec n) (p : ℝ[X]) (d : ℕ) (a u : ℝ) :=
  ∃ (r : ℝ[X]) (v : Fin (n+1) → ℝ), r.natDegree ≤ d ∧ r.eval (-a)=p.eval (-a) ∧
    |r.eval (-(2*a))/p.eval (-(2*a))-1| ≤ u ∧
    (∀ f : ℝ[X], (f=0 ∨ f.natDegree < d) →
      proj x z r f=∑ j, z j*v j*f.eval (x j)) ∧
    E (CradleScale.wt x z a) v ≤ u^2*E (CradleScale.wt x w a) (ev x p)

variable (h : Data x w z p q l d e)
include h

theorem close {r : ℝ[X]} {v : Vec n} (pa : 0 < a)
    (dr : r.natDegree ≤ d) (ra : r.eval (-a)=p.eval (-a))
    (res : ∀ f : ℝ[X], (f=0 ∨ f.natDegree < d) →
      proj x z r f=∑ j, z j*v j*f.eval (x j))
    (norm : E (CradleScale.wt x z a) v ≤ u^2*E (CradleScale.wt x w a) (ev x p)) :
    let g := r-C (ratio p q a)*q
    g.natDegree ≤ d ∧ E (CradleScale.wt x w a) (ev x g) ≤ 4*u^2*E (CradleScale.wt x w a) (ev x p) := by
  let g := r-C (ratio p q a)*q
  have dg : g.natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le dr ((natDegree_C_mul_le _ _).trans h.dq))
  have ga : g.eval (-a)=0 := by simp [g,ra,ratio,nonq h pa.le]
  obtain ⟨f,df,eq⟩ := vanish dg ga
  have id : proj x z g f=∑ j, z j*v j*f.eval (x j) := by
    rw [←res f df]
    calc
      _ = proj x z r f-ratio p q a*proj x z q f := by
        rw [proj,proj,proj,mul_sum,←sum_sub_distrib]
        exact sum_congr rfl fun j _ => by unfold g;rw [eval_sub,eval_mul,eval_C];ring
      _ = _ := by rw [ort_zero h.oq _ df,mul_zero,sub_zero]
  have pt (j) :
      CradleScale.wt x w a j*(ev x g j)^2 ≤
        2*(CradleScale.wt x z a j*(v j)^2)+
        4*(z j*g.eval (x j)*f.eval (x j)-z j*v j*f.eval (x j)) := by
    have px : 0<x j+a := add_pos_of_nonneg_of_pos (h.px j) pa
    have sm : w j ≤ 2*z j := by
      linarith only [abs_le.mp (h.ne j),h.pw j,mul_le_mul_of_nonneg_right h.se (h.pw j)]
    have t := eq (x j)
    unfold CradleScale.wt ev
    field_simp
    linarith only [mul_le_mul_of_nonneg_right sm (sq_nonneg (g.eval (x j))),
      mul_nonneg (pz h j) (sq_nonneg (g.eval (x j)-v j)),
      congrArg (fun b : ℝ => 4*(z j*g.eval (x j)-z j*v j)*b) t]
  have sm := sum_le_sum (s:=univ) (fun j _ => pt j)
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib] at sm
  change E (CradleScale.wt x w a) (ev x g) ≤
    2*E (CradleScale.wt x z a) v+4*(proj x z g f-_) at sm
  rw [id,sub_self,mul_zero,add_zero] at sm
  refine ⟨dg,sm.trans ?_⟩
  linarith only [norm,ep (wp h.px (pz h) pa.le) v]

theorem near_log (ha : 0 ≤ a) (za : ∀ i, x i+a=0 → w i=0) (hb : 0 ≤ b)
    (v : liftOK x w p d a b) :
    |Real.log (ratio p q a)-Real.log (ratio p q b)| ≤
      2*|ratio p q a/ratio p q b-1| := by
  let r := ratio p q a / ratio p q b
  have m := v (change p q a) (dP h) e h.pe (error1 h ha za)
  have z : (change p q a).eval (-b)/p.eval (-b) = 1-r := by
    unfold r change
    rw [eval_sub,eval_mul,eval_C]
    unfold ratio
    have np := nonp h hb
    have nq := nonq h hb
    have na := nonq h ha
    field_simp
  rw [z,←neg_sub,abs_neg] at m
  have y := abs_nonneg (r-1)
  have sm : |r-1| ≤ 1/2 := by linarith [h.se]
  have g := taylor y sm (le_refl |r-1|)
  rw [←Real.log_div (nonratio h ha) (nonratio h hb)]
  change |Real.log r| ≤ 2*|r-1|
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp g,abs_le.mp (le_refl |r-1|),
    mul_le_mul_of_nonneg_left sm y,y]

theorem local_step (pa : 0<a) (check : Test x w z p d a u) :
    |Real.log (ratio p q (2*a))-Real.log (ratio p q a)| ≤ 10*u := by
  obtain ⟨r,v,dr,ra,rb,res,norm⟩ := check
  have pu := (abs_nonneg _).trans rb
  have h₁ := close h pa dr ra res norm
  have pb : 0<2*a := by positivity
  have za (i) (g : x i+a=0) : w i=0 := by linarith [h.px i]
  have l := lift_right h pa.le za pb (by linarith) (fun i => .inl (by linarith [h.px i]))
  have h₂ := l _ h₁.1 u pu h₁.2
  have y : (r-C (ratio p q a)*q).eval (-(2*a))/p.eval (-(2*a)) =
      r.eval (-(2*a))/p.eval (-(2*a)) - ratio p q a/ratio p q (2*a) := by
    rw [eval_sub,eval_mul,eval_C,sub_div]
    have r : ratio p q (2*a)=p.eval (-(2*a))/q.eval (-(2*a)) := rfl
    rw [r,div_div_eq_mul_div]
  rw [y] at h₂
  rw [abs_sub_comm]
  refine (near_log h pa.le za pb.le l).trans ?_
  have e := abs_sub_le (ratio p q a/ratio p q (2*a)) (r.eval (-(2*a))/p.eval (-(2*a))) 1
  rw [abs_sub_comm (ratio p q a/ratio p q (2*a)) (r.eval (-(2*a))/p.eval (-(2*a)))] at e
  linarith only [e,h₂,rb]

theorem origin (h0 : x 0=0) (fl : ∀ i, i≠0 → 1 ≤ x i) (pt : 0<t)
    (nz : 0<w 0) (base : t*E w (ev x p) ≤ w 0) :
    |Real.log (ratio p q t)| ≤ 8*e := by
  have za (i) (g : x i+t=0) : w i=0 := by linarith [h.px i]
  have l := lift_atom h h0 fl pt nz.ne' base
  have a := near_log h pt.le za le_rfl l
  have b := l (change p q t) (dP h) e h.pe (error1 h pt.le za)
  have r0 : ratio p q 0=1 := by simp [ratio,h.p0,h.q0]
  rw [r0,Real.log_one,sub_zero,div_one] at a
  simp only [change,neg_zero,eval_sub,eval_mul,eval_C,h.p0,h.q0,mul_one,div_one] at b
  rw [abs_sub_comm] at b
  linarith only [a,b]

theorem cascade (h0 : x 0=0) (fl : ∀ i, i≠0 → 1 ≤ x i) (pt : 0<t)
    (nz : 0<w 0) (base : t*E w (ev x p) ≤ w 0) (δ : ℕ → ℝ)
    (tests : ∀ j < L, Test x w z p d (t*2^j) (δ j)) :
    |Real.log (ratio p q (t*2^L))| ≤ 8*e+10*∑ j ∈ range L, δ j := by
  induction L with
  | zero => simpa using origin h h0 fl pt nz base
  | succ L ih =>
    have v := local_step h (by positivity : 0<t*2^L) (tests L (by omega))
    have r := ih (fun j hj => tests j (by omega))
    rw [sum_range_succ,show t*2^(L+1)=2*(t*2^L) by ring]
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp v,abs_le.mp r]

theorem top (pa : 0<a) (mx : ∀ i, x i ≤ a) :
    |Real.log (E z (ev x q)/E w (ev x p)) + 2*Real.log (ratio p q a)| ≤ 40*e := by
  have za (i) (g : x i+a=0) : w i=0 := by linarith [h.px i]
  have eq : ev x (change p q a) = err (ev x p) (ev x q) (ratio p q a) := by
    funext i;simp only [ev,change,eval_sub,eval_mul,eval_C,err]
  have r := top_bound h.pw h.px pa mx (error1 h pa.le za)
  rw [eq] at r
  have est := adapt h.pw h.ne h.pe h.se r
  let b := (ratio p q a)^2*E z (ev x q)
  have pb : 0<b := mul_pos (sq_pos_of_ne_zero (nonratio h pa.le)) h.pq
  have pp := h.pp
  have log : Real.log (E z (ev x q)/E w (ev x p)) + 2*Real.log (ratio p q a) =
      Real.log (b/E w (ev x p)) := by
    rw [Real.log_div h.pq.ne' pp.ne',Real.log_div pb.ne' pp.ne']
    unfold b
    rw [Real.log_mul (sq_pos_of_ne_zero (nonratio h pa.le)).ne' h.pq.ne',Real.log_pow]
    push_cast;ring
  rw [log,abs_le]
  constructor
  · rw [neg_le,←Real.log_inv,inv_div,Real.log_le_iff_le_exp (div_pos pp pb)]
    exact ((div_le_iff₀ pb).mpr est.2).trans (by linarith [Real.add_one_le_exp (40*e)])
  rw [Real.log_le_iff_le_exp (div_pos pb pp)]
  exact ((div_le_iff₀ pp).mpr est.1).trans (by linarith [Real.add_one_le_exp (40*e)])

end
end CradleTrial

open Polynomial CradleScale Finset
set_option maxHeartbeats 2000000

theorem cradle_dyadic_trial_stability {n d L : ℕ} {x w z : Fin (n+1) → ℝ}
    {p q l : Polynomial ℝ} {e t : ℝ} (h : CradleDrift.Data x w z p q l d e)
    (h0 : x 0=0) (fl : ∀ i, i≠0 → 1 ≤ x i) (pt : 0<t)
    (nz : 0<w 0) (base : t*CradleScale.E w (CradleScale.ev x p) ≤ w 0)
    (mx : ∀ i, x i ≤ t*2^L) (δ : ℕ → ℝ)
    (tests : ∀ j < L, CradleTrial.Test x w z p d (t*2^j) (δ j)) :
    |Real.log (CradleScale.E z (CradleScale.ev x q)/CradleScale.E w (CradleScale.ev x p))| ≤
      56*e+20*∑ j ∈ range L, δ j := by
  have v := CradleTrial.cascade h h0 fl pt nz base δ tests
  have t := CradleTrial.top h (by positivity) mx
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp v,abs_le.mp t]
