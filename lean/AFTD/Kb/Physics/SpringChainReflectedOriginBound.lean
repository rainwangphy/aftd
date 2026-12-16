import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainReflectedTrialDoubling
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique

/-!
# spring_chain_reflected_origin_bound

Topic: classical_mechanics   Node: 0f97cfdb68f5

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Divide the difference between the trial and the exact row rescaled at −a by X+a. Use reflection to replace the trial in the pairing by its residual and estimate the norm of the difference by the residual norm. Its one term at the zero frequency controls the ratio.

Given ordered squared frequencies x starting at zero and a spectral system V, let q of degree ≤i interpolate row i of V. Let p have degree ≤i with p(0)=1 and s have degree ≤n−i. For a>0 and e≥0, if the squared norm of p(xⱼ)−(−1)^j s(xⱼ) with weights V.pⱼ/(xⱼ+a) is at most V.p₀ e²/a then |p(−a)/q(−a)−1|≤e.
-/

open Finset Polynomial CradleScale
set_option maxHeartbeats 1800000

theorem spring_chain_reflected_origin_bound {n : ℕ} {a e : ℝ}
    {x m : Fin (n+1) → ℝ} {k : Fin n → ℝ} (V : CradleCuts.Spectral x m k)
    (hx : StrictMono x) (h0 : x 0=0) (i : Fin (n+1))
    {p q s : Polynomial ℝ} (dq : q.natDegree ≤ i.val) (vq : ∀ j, q.eval (x j)=V.v i j)
    (pa : 0 < a) (pe : 0 ≤ e) (dp : p.natDegree ≤ i.val) (p0 : p.eval 0=1)
    (ds : s.natDegree+i.val ≤ n)
    (res : (∑ j, V.p j/(x j+a)*(p.eval (x j)-(-1:ℝ)^j.val*s.eval (x j))^2) ≤
      V.p 0/a*e^2) :
    |p.eval (-a)/q.eval (-a)-1| ≤ e := by
  have px (j) : 0 ≤ x j := by simpa only [h0] using hx.monotone (Fin.zero_le j)
  have q0 : q.eval 0=1 := by rw [←h0,vq,V.dc]
  have op : ort x V.p q i.val := by
    intro f df
    simp only [proj,vq]
    exact zero_poly V i f df
  have pp : 0 < E V.p (ev x q) := by
    have w := V.orth i i
    rw [if_pos rfl] at w
    simp only [E,ev,vq,pow_two,←mul_assoc,w]
    exact one_div_pos.mpr (V.hm _)
  have ne := nonroot dq op px (fun j => (V.pp j).le) pp pa
  let b := p.eval (-a)/q.eval (-a)
  let g := p - C b*q
  let v (j) := p.eval (x j)-(-1:ℝ)^j.val*s.eval (x j)
  let w (j) := V.p j/(x j+a)
  have pw (j) : 0 < w j := div_pos (V.pp _) (add_pos_of_nonneg_of_pos (px _) pa)
  have dg : g.natDegree ≤ i.val :=
    (natDegree_sub_le _ _).trans (max_le dp ((natDegree_C_mul_le _ _).trans dq))
  have ga : g.eval (-a)=0 := by simp [g,b,ne]
  obtain ⟨f,df,eq⟩ := CradleScale.vanish dg ga
  have id : proj x V.p g f=∑ j, V.p j*v j*f.eval (x j) := by
    rw [←CradleMirror.reflect (r:=p) V hx ds f df]
    calc
      _ = proj x V.p p f-b*proj x V.p q f := by
        rw [proj,proj,proj,mul_sum,←sum_sub_distrib]
        exact sum_congr rfl fun j _ => by unfold g;rw [eval_sub,eval_mul,eval_C];ring
      _ = _ := by rw [ort_zero op _ df,mul_zero,sub_zero]
  have step (j) : w j*(g.eval (x j))^2 ≤ w j*(v j)^2+
      2*(V.p j*g.eval (x j)*f.eval (x j)-V.p j*v j*f.eval (x j)) := by
    have po := add_pos_of_nonneg_of_pos (px j) pa
    unfold w
    field_simp
    linarith only [mul_nonneg (V.pp j).le (sq_nonneg (g.eval (x j)-v j)),
      congrArg (fun y : ℝ => 2*(V.p j*g.eval (x j)-V.p j*v j)*y) (eq (x j))]
  have hi := sum_le_sum (s:=univ) (fun j _ => step j)
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib] at hi
  unfold proj at id
  rw [id,sub_self,mul_zero,add_zero] at hi
  have lo := single_le_sum (f:=fun j => w j*(g.eval (x j))^2)
    (fun j _ => mul_nonneg (pw j).le (sq_nonneg _)) (mem_univ 0)
  have at0 : g.eval (x 0)=1-b := by rw [h0];simp [g,p0,q0]
  have w0 : w 0=V.p 0/a := by simp [w,h0]
  have r := lo.trans (hi.trans res)
  rw [at0,←w0] at r
  apply le_of_sq_le_sq _ pe
  rw [sq_abs,sub_sq_comm]
  exact le_of_mul_le_mul_left r (pw _)
