import AFTD.Prelude
import AFTD.Kb.Physics.CradleLogNormFirstVariation
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_reflected_trial_doubling

Topic: classical_mechanics   Node: a31304b79fdc

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Let x be a strictly increasing list of n+1 squared frequencies starting at zero with free spring-chain spectral data V. At site i take a polynomial q of degree at most i with q(xⱼ)=V.vᵢⱼ. Let a>0, 0≤u≤1/100, and let p,r,s be real polynomials with p nonzero at −a and −2a, r of degree at most i and s of degree at most n−i. Suppose r(−a)=p(−a), |r(−2a)/p(−2a)−1|≤u. In the weighted squared norm on x with weights V.pⱼ/(xⱼ+a), assume the difference between r(xⱼ) and (−1)^j s(xⱼ) has squared norm at most u² times that of r. Then the absolute change in log |p/q| from −a to −2a is at most 10u.
-/

namespace CradleMirror
open Polynomial Finset CradleScale CradleDrift
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 1900000
variable {n d : ℕ} {x m w : Vec n} {k : Fin n → ℝ}
    {p q r s : ℝ[X]} {a t u : ℝ}

theorem self (px : ∀ i, 0 ≤ x i) (pw : ∀ i, 0 ≤ w i)
    (dq : q.natDegree ≤ d) (q0 : q.eval 0=1)
    (oq : ort x w q d) (pq : 0 < E w (ev x q)) :
    Data x w w q q 0 d 0 :=
  ⟨px,pw,le_rfl,by norm_num,fun i => by simp,dq,dq,.inl rfl,q0,q0,oq,oq,pq,pq,
    fun f _ => by simp [proj]⟩

theorem reflect (V : Spectral x m k) (hx : StrictMono x)
    (ds : s.natDegree + d ≤ n)
    (f : ℝ[X]) (df : f=0 ∨ f.natDegree < d) :
    proj x V.p r f=∑ j, V.p j*(r.eval (x j)-(-1:ℝ)^j.val*s.eval (x j))*f.eval (x j) := by
  rcases df with h|h
  · simp [proj,h]
  have sm : (s*f).natDegree < (Fin.last n).val :=
    natDegree_mul_le.trans_lt (by rw [Fin.val_last];omega)
  have z := zero_poly V (Fin.last n) (s*f) sm
  have sg (j) : V.v (Fin.last n) j=(-1:ℝ)^j.val := CradleWave.parity V hx j
  simp only [eval_mul,sg] at z
  rw [←sub_zero (proj _ _ _ _),←z,proj,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem estimate (h : Data x w w q q 0 d 0) (pa : 0<a)
    (pu : 0≤u) (su : u ≤ 1/100)
    (dr : r.natDegree ≤ d)
    (v : Vec n)
    (res : ∀ f : ℝ[X], (f=0 ∨ f.natDegree < d) →
      proj x w r f=∑ j, w j*v j*f.eval (x j))
    (norm : E (CradleScale.wt x w a) v ≤ u^2*E (CradleScale.wt x w a) (ev x r)) :
    let g := r-C (ratio r q a)*q
    E (CradleScale.wt x w a) (ev x g) ≤
      4*(u*|ratio r q a|)^2*E (CradleScale.wt x w a) (ev x q) := by
  let b := ratio r q a
  let g := r-C b*q
  have dg : g.natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le dr ((natDegree_C_mul_le _ _).trans h.dq))
  have ga : g.eval (-a)=0 := by simp [g,b,ratio,nonq h pa.le]
  obtain ⟨f,df,eq⟩ := vanish dg ga
  have id : proj x w g f=∑ j, w j*v j*f.eval (x j) := by
    rw [←res f df]
    calc
      _ = proj x w r f-b*proj x w q f := by
        rw [proj,proj,proj,mul_sum,←sum_sub_distrib]
        exact sum_congr rfl fun j _ => by unfold g;rw [eval_sub,eval_mul,eval_C];ring
      _ = _ := by rw [ort_zero h.oq _ df,mul_zero,sub_zero]
  let W := CradleScale.wt x w a
  have pw : ∀ i, 0 ≤ W i := wp h.px h.pw pa.le
  have lo : E W (ev x g) ≤ E W v := by
    have z (i) : W i*(ev x g i)^2 ≤ W i*(v i)^2+
        2*(w i*g.eval (x i)*f.eval (x i)-w i*v i*f.eval (x i)) := by
      have po : 0<x i+a := add_pos_of_nonneg_of_pos (h.px i) pa
      unfold W CradleScale.wt ev
      field_simp
      linarith only [mul_nonneg (h.pw i) (sq_nonneg (g.eval (x i)-v i)),
        congrArg (fun y : ℝ => 2*(w i*g.eval (x i)-w i*v i)*y) (eq (x i))]
    have y := sum_le_sum (s:=univ) (fun i _ => z i)
    simp only [sum_add_distrib,←mul_sum,sum_sub_distrib] at y
    change E W (ev x g) ≤ E W v+2*(proj x w g f-_) at y
    rwa [id,sub_self,mul_zero,add_zero] at y
  have hi : E W (ev x r) ≤ 2*E W (ev x g)+2*b^2*E W (ev x q) := by
    rw [E,E,E,mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    simp only [ev,g,eval_sub,eval_mul,eval_C]
    linarith only [mul_nonneg (pw i) (sq_nonneg (r.eval (x i)-2*b*q.eval (x i)))]
  change E W v ≤ u^2*E W (ev x r) at norm
  have small : u^2 ≤ 1/4 := by nlinarith
  change E W (ev x g) ≤ 4*(u*|b|)^2*E W (ev x q)
  rw [mul_pow,sq_abs]
  linarith only [lo,norm,mul_le_mul_of_nonneg_left hi (sq_nonneg u),
    mul_le_mul_of_nonneg_right small (ep pw (ev x g))]

theorem log (pu : 0≤u) (su : u≤1/2) (z : |t-1|≤u) :
    |Real.log t|≤2*u := by
  have y := (abs_add_le (Real.log t-(t-1)) (t-1)).trans
    (add_le_add (taylor pu su z) z)
  rw [sub_add_cancel] at y
  nlinarith

theorem step (h : Data x w w q q 0 d 0) (pa : 0<a)
    (pu : 0≤u) (su : u ≤ 1/100)
    (dr : r.natDegree ≤ d) (na : p.eval (-a)≠0) (nb : p.eval (-(2*a))≠0)
    (ra : r.eval (-a)=p.eval (-a)) (rb : |r.eval (-(2*a))/p.eval (-(2*a))-1|≤u)
    (v : Vec n)
    (res : ∀ f : ℝ[X], (f=0 ∨ f.natDegree < d) →
      proj x w r f=∑ j, w j*v j*f.eval (x j))
    (norm : E (CradleScale.wt x w a) v ≤ u^2*E (CradleScale.wt x w a) (ev x r)) :
    |Real.log (ratio p q (2*a))-Real.log (ratio p q a)| ≤ 10*u := by
  have b := estimate h pa pu su dr v res norm
  have za (i) (g : x i+a=0) : w i=0 := by linarith [h.px i]
  have pb : 0<2*a := by positivity
  have l := lift_right h pa.le za pb (by linarith) (fun i => .inl (by linarith [h.px i]))
  have dg : (r-C (ratio r q a)*q).natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le dr ((natDegree_C_mul_le _ _).trans h.dq))
  have y := l _ dg _ (mul_nonneg pu (abs_nonneg _)) b
  have nz := nonq h pb.le
  have ne : ratio r q a ≠ 0 := div_ne_zero (ra.trans_ne na) (nonq h pa.le)
  have re : ratio r q a = ratio p q a := by rw [ratio,ra];rfl
  have test : |ratio r q (2*a)/ratio r q a-1| ≤ 4*u := by
    rw [div_sub_one ne,abs_div,div_le_iff₀ (abs_pos.mpr ne),mul_assoc]
    rw [eval_sub,eval_mul,eval_C,sub_div,mul_div_cancel_right₀ _ nz] at y
    exact y
  have nr : r.eval (-(2*a)) ≠ 0 := by
    intro e
    rw [e,zero_div,zero_sub,abs_neg,abs_one] at rb
    linarith
  have z := log (by positivity) (by linarith) test
  have f := log pu (by linarith) rb
  have rr : ratio r q (2*a) ≠ 0 := div_ne_zero nr nz
  rw [Real.log_div rr ne,re] at z
  rw [Real.log_div nr nb] at f
  rw [ratio,Real.log_div nr nz] at z
  rw [ratio,Real.log_div nb nz,abs_le]
  constructor <;> linarith only [abs_le.mp z,abs_le.mp f]

end
end CradleMirror

open CradleScale CradleDrift Polynomial

theorem spring_chain_reflected_trial_doubling {n : ℕ} {a u : ℝ}
    {x m : Fin (n+1) → ℝ} {k : Fin n → ℝ} (V : CradleCuts.Spectral x m k)
    (hx : StrictMono x) (h0 : x 0=0) (i : Fin (n+1))
    {p q r s : ℝ[X]} (dq : q.natDegree ≤ i.val) (vq : ∀ j, q.eval (x j)=V.v i j)
    (pa : 0<a) (pu : 0≤u) (su : u ≤ 1/100)
    (dr : r.natDegree ≤ i.val) (ds : s.natDegree + i.val ≤ n)
    (na : p.eval (-a)≠0) (nb : p.eval (-(2*a))≠0)
    (ra : r.eval (-a)=p.eval (-a)) (rb : |r.eval (-(2*a))/p.eval (-(2*a))-1|≤u)
    (res : (∑ j, V.p j/(x j+a)*(r.eval (x j)-(-1:ℝ)^j.val*s.eval (x j))^2) ≤
      u^2*(∑ j, V.p j/(x j+a)*r.eval (x j)^2)) :
    |Real.log (p.eval (-(2*a))/q.eval (-(2*a))) - Real.log (p.eval (-a)/q.eval (-a))| ≤
      10*u := by
  have px (j) : 0 ≤ x j := by simpa only [h0] using hx.monotone (Fin.zero_le j)
  have eq : q.eval 0=1 := by rw [←h0,vq,V.dc]
  have oq : ort x V.p q i.val := by
    intro f df
    simp only [proj,vq]
    exact zero_poly V i f df
  have pq : 0<E V.p (ev x q) := by
    have w := V.orth i i
    rw [if_pos rfl] at w
    simp only [E,ev,vq,pow_two,←mul_assoc,w]
    exact one_div_pos.mpr (V.hm _)
  have h := CradleMirror.self px (fun j => (V.pp j).le) dq eq oq pq
  exact CradleMirror.step h pa pu su dr na nb ra rb (fun j => r.eval (x j)-(-1:ℝ)^j.val*s.eval (x j))
    (CradleMirror.reflect V hx ds) res
