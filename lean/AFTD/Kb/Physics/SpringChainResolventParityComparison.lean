import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainIntervalNormComparison
import AFTD.Kb.Physics.CradleIntervalPoleBound
import AFTD.Kb.Physics.CradleCauchyDifferenceBound
import AFTD.Kb.Physics.SpringChainParityStability
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainDiscrepancyStability
import AFTD.Kb.Physics.SpringChainFromSpectralCuts
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_resolvent_parity_comparison

Topic: classical_mechanics   Node: bda5094133f8

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. At the negative evaluation point use polynomial division and CradleWave.inv_at to compute the signed square norm exactly. On the fixed parity the weights compare by CradleOmit.prod_bound. The remaining positive term has a denominator given by the full spectral product. Bound the logarithm of the product ratio via CradleLevel.layer on t/(t²+a), whose superlevel sets are intervals, and a summable squared reciprocal error.

Let two spectral systems have frequency lists u and v from zero, each with gaps at least G, G≥6400C and C≥1. One parity of labels is unchanged. Suppose all shifts have magnitude ≤4 and their sum over any interval of length L has magnitude ≤C√L. Scale the new weights by c>0 to preserve the weight at zero times the product of positive squared frequencies. Then, for every a>0, the squared polynomial norm with weights divided by squared frequency plus a is at most 4+exp(4C+256) times its original value through degree n/2.
-/

open Finset
set_option maxHeartbeats 5200000
set_option maxRecDepth 3600
namespace CradleResolve
noncomputable section
open CradleCuts hiding P
variable {n : ℕ} {u v x m : Fin (n+1) → ℝ} {k : Fin n → ℝ} {a C : ℝ}

lemma slope (v0 : v 0=0) (pc : 1 ≤ C) (pa : 0 < a)
    (sep : ∀ i j : Fin (n+1), i ≤ j → (j.val:ℝ)-i.val ≤ v j-v i)
    (w : Fin (n+1) → ℝ) (cost : ∀ i j : Fin (n+1), i ≤ j →
      |∑ l ∈ Finset.Icc i j, w l| ≤ C*Real.sqrt ((j.val:ℝ)+1-i.val)) :
    |∑ j, w j*(v j/(v j^2+a))| ≤ 2*C := by
  let f := fun j => v j/(v j^2+a)
  have lb (j) : (j.val:ℝ) ≤ v j := by simpa [v0] using sep 0 j (Fin.zero_le _)
  have pos (j) : 0 ≤ v j := le_trans (by positivity) (lb j)
  have top (j) : f j ≤ 1 := by
    unfold f
    rw [div_le_iff₀ (by positivity),one_mul]
    by_cases h : j=0
    · rw [h,v0];linarith
    have p : (1:ℝ) ≤ j.val := by exact_mod_cast (show 1 ≤ j.val from Fin.pos_of_ne_zero h)
    nlinarith [lb j]
  rw [←mul_one (2*C),←Real.sqrt_one]
  refine CradleLevel.layer f w (fun j => div_nonneg (pos _) (by positivity))
    zero_le_one top (by linarith) ?_
  intro t pt
  let S := univ.filter fun i => t ≤ f i
  change |∑ i ∈ S, w i| *Real.sqrt t ≤ C
  by_cases ne : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty,abs_zero,zero_mul];linarith
  let i := S.min' ne
  let j := S.max' ne
  have mi : i ∈ S := min'_mem _ _
  have mj : j ∈ S := max'_mem _ _
  have ij := le_max' _ _ mi
  have mem (l) : l ∈ S ↔ t*(v l^2+a) ≤ v l := by
    simp only [S,mem_filter,mem_univ,true_and,f,le_div_iff₀ (by positivity : 0 < v l^2+a)]
  have mono : Monotone v := by
    intro l r h
    have p : (l.val:ℝ) ≤ r.val := by exact_mod_cast (show l.val ≤ r.val from h)
    linarith [sep l r h]
  have c := (mem i).mp mi
  have d := (mem j).mp mj
  have eq : S=Icc i j := by
    ext l
    rw [mem_Icc]
    refine ⟨fun h => ⟨min'_le _ _ h,le_max' _ _ h⟩,fun h => (mem l).mpr ?_⟩
    have r := mono h.1
    have s := mono h.2
    by_cases z : v j=v i
    · rw [show v l=v i by linarith];exact c
    apply le_of_mul_le_mul_left _ (sub_pos.mpr (lt_of_le_of_ne (r.trans s) (Ne.symm z)))
    linarith only [mul_le_mul_of_nonneg_right c (sub_nonneg.mpr s),
      mul_le_mul_of_nonneg_right d (sub_nonneg.mpr r),
      mul_nonneg pt.le (mul_nonneg (sub_nonneg.mpr r)
        (mul_nonneg (sub_nonneg.mpr s) (sub_nonneg.mpr (r.trans s))))]
  have z : i ≠ 0 := by intro e;rw [e,v0] at c;nlinarith
  have lp : (1:ℝ) ≤ i.val := by exact_mod_cast (show 1 ≤ i.val from Fin.pos_of_ne_zero z)
  have vp : 0 < v j := by linarith [lb i,mono ij]
  have endp : v j * t ≤ 1 := by
    apply le_of_mul_le_mul_left _ vp
    linarith only [d,mul_pos pt pa]
  have len : ((j.val:ℝ)+1-i.val)*t ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [lb j] : (j.val:ℝ)+1-i.val ≤ v j) pt.le) endp
  rw [eq]
  apply (mul_le_mul_of_nonneg_right (cost _ _ ij) (Real.sqrt_nonneg t)).trans
  have cast : (i.val:ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from ij)
  rw [mul_assoc,←Real.sqrt_mul (by linarith)]
  exact mul_le_of_le_one_right (by linarith) (Real.sqrt_le_one.mpr len)

lemma det (u0 : u 0=0) (v0 : v 0=0) (pc : 1 ≤ C) (pa : 0 < a)
    (sep : ∀ i j : Fin (n+1), i ≤ j → (j.val:ℝ)-i.val ≤ v j-v i)
    (short : ∀ j, |u j-v j| ≤ 4)
    (cost : ∀ i j : Fin (n+1), i ≤ j →
      |∑ l ∈ Finset.Icc i j, (u l-v l)| ≤ C*Real.sqrt ((j.val:ℝ)+1-i.val)) :
    (∏ j, (u j^2+a)) ≤ Real.exp (4*C+256)*(∏ j, (v j^2+a)) := by
  have r := slope v0 pc pa sep (fun j => u j-v j) cost
  have lb (j) : (j.val:ℝ) ≤ v j := by simpa [v0] using sep 0 j (Fin.zero_le _)
  have pos (j) : 0 ≤ v j := le_trans (by positivity) (lb j)
  have dist (i j) (lt : i < j) : 1 ≤ v j-v i := by
    have p : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from lt)
    linarith only [p,sep i j lt.le]
  have decay : (∑ j, (1/(v j+1))^2) ≤ 4 := by
    have sep' (i j) (h : i ≠ j) : 1 ≤ |v i+1-(v j+1)| := by
      rcases lt_or_gt_of_ne h with h|h
      · linarith [dist i j h,neg_le_abs (v i+1-(v j+1))]
      linarith [dist j i h,le_abs_self (v i+1-(v j+1))]
    simpa only [sub_zero] using CradleResponse.decay (x:=fun i => v i+1) sep' (z:=0)
      (fun i => by linarith [pos i,le_abs_self (v i+1-0)])
  have step (i) :
      Real.log ((u i^2+a)/(v i^2+a)) ≤
        2*((u i-v i)*(v i/(v i^2+a)))+64*(1/(v i+1))^2 := by
    have pv : 0 < v i^2+a := by positivity
    have e : (u i^2+a)/(v i^2+a)-1 =
        2*((u i-v i)*(v i/(v i^2+a)))+(u i-v i)^2/(v i^2+a) := by field_simp;ring
    apply (Real.log_le_sub_one_of_pos (div_pos (by positivity) pv)).trans
    rw [e]
    apply add_le_add_right
    by_cases z : i=0
    · rw [z,u0,v0];norm_num
    have p : (1:ℝ) ≤ i.val := by exact_mod_cast (show 1 ≤ i.val from Fin.pos_of_ne_zero z)
    have p1 : 1 ≤ v i := p.trans (lb i)
    rw [div_pow,one_pow,←mul_div_assoc,mul_one,div_le_div_iff₀ pv (by positivity)]
    have sq : (u i-v i)^2 ≤ 16 := by nlinarith [sq_abs (u i-v i),short i,abs_nonneg (u i-v i)]
    apply (mul_le_mul_of_nonneg_right sq (sq_nonneg (v i+1))).trans
    nlinarith
  have pv : 0 < ∏ j, (v j^2+a) := prod_pos fun j _ => by positivity
  rw [←div_le_iff₀ pv,←prod_div_distrib]
  have pe (i) : 0 < (u i^2+a)/(v i^2+a) := by positivity
  apply (Real.log_le_log_iff (prod_pos (fun i _ => pe i)) (Real.exp_pos _)).mp
  rw [Real.log_prod (fun i _ => (pe i).ne'), Real.log_exp]
  apply (sum_le_sum (s:=univ) (fun i _ => step i)).trans
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  linarith only [(abs_le.mp r).2,decay]


def Z (x w : Fin (n+1) → ℝ) (p : Polynomial ℝ) (a : ℝ) (j : Fin (n+1)) :=
  w j/(x j+a)*(p.eval (x j))^2

lemma signed (V : Spectral x m k) (hx : StrictMono x) (x0 : x 0=0) (pa : 0<a)
    (p : Polynomial ℝ) (dp : 2*p.natDegree ≤ n) :
    (∑ j, (-1:ℝ)^j.val*Z x V.p p a j) * (∏ j, (x j+a)) =
      V.p 0*CradleWave.P x*(p.eval (-a))^2 := by
  have pos (j) : 0 ≤ x j := by simpa [x0] using hx.monotone (Fin.zero_le j)
  have pd (j) : 0 < x j+a := add_pos_of_nonneg_of_pos (pos j) pa
  have inv := CradleWave.inv_at V x0 (-a) (fun j => by linarith [pos j])
  let D := ∏ i ∈ univ.erase (0 : Fin (n+1)), (x i+a)
  let F := CradleWave.A V ∅ (fun j => 1/(-a-x j))
  simp only [sub_neg_eq_add] at inv
  have inv' : F*D*(-a) = CradleWave.P x := (eq_div_iff (neg_ne_zero.mpr pa.ne')).mp inv
  have deteq : (∏ j, (x j+a)) = D*a := by
    rw [←prod_erase_mul _ _ (mem_univ 0),x0,zero_add]
  have sg (j) : V.v (Fin.last n) j=(-1:ℝ)^j.val := CradleWave.parity V hx j
  have deg : (p^2-Polynomial.C (p.eval (-a)^2)).natDegree ≤ n := by
    apply (Polynomial.natDegree_sub_le _ _).trans
    rw [Polynomial.natDegree_pow,Polynomial.natDegree_C]
    exact max_le dp (Nat.zero_le _)
  obtain ⟨q,hq,eq⟩ := CradleScale.vanish (a:=a) deg (by simp)
  have zero : ∑ j, V.p j*(-1:ℝ)^j.val*q.eval (x j)=0 := by
    rcases hq with h|h
    · simp [h]
    simpa only [sg] using CradleScale.zero_poly V (Fin.last n) q h
  have main : (∑ j, (-1:ℝ)^j.val*Z x V.p p a j) =
      - (V.p 0 * p.eval (-a)^2) * F := by
    rw [←add_zero (- _ * F),←zero]
    unfold F CradleWave.A
    rw [mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have e := eq (x j)
    simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_C] at e
    simp only [Z,CradleWave.w,CradleWave.s,sg,CradleCuts.factors,prod_empty,mul_one]
    rw [show -a-x j= -(x j+a) by ring,div_neg]
    have h0 := (V.pp 0).ne'
    have h1 := (pd j).ne'
    field_simp
    linear_combination (V.p j) * e
  rw [main,deteq,←inv']
  ring

lemma folded {f g : Fin (n+1) → ℝ} {σ b : ℝ}
    (pf : ∀ j, 0 ≤ f j) (_pg : ∀ j, 0 ≤ g j) (pb : 0 ≤ b)
    (ss : σ^2=1)
    (point : ∀ j : Fin (n+1), (-1:ℝ)^j.val=σ → g j ≤ 2*f j)
    (sg : 0 ≤ ∑ j, (-1:ℝ)^j.val*g j)
    (le : (∑ j, (-1:ℝ)^j.val*g j) ≤ b*(∑ j, (-1:ℝ)^j.val*f j)) :
    (∑ j, g j) ≤ (4+b)*(∑ j, f j) := by
  have s (j : Fin (n+1)) : (-1:ℝ)^j.val=σ ∨ (-1:ℝ)^j.val= -σ := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [ss,←pow_mul,mul_comm,pow_mul];norm_num
  have w (j : Fin (n+1)) : g j+σ*((-1:ℝ)^j.val*g j) ≤ 4*f j := by
    rcases s j with h|h
    · rw [h,←mul_assoc,←sq,ss,one_mul];linarith [point j h]
    rw [h,←mul_assoc,mul_neg,←sq,ss];linarith [pf j]
  have t := sum_le_sum (s:=univ) (fun j _ => w j)
  rw [sum_add_distrib,←mul_sum,←mul_sum] at t
  have lower : 0 ≤ b*∑ j, f j := mul_nonneg pb (sum_nonneg (fun j _ => pf j))
  rcases sq_eq_one_iff.mp ss with h|h
  · rw [h,one_mul] at t;linarith only [lower,sg,t]
  rw [h,neg_one_mul] at t
  have u : (∑ j, (-1:ℝ)^j.val*f j) ≤ ∑ j, f j := by
    refine sum_le_sum fun j _ => ?_
    rcases neg_one_pow_eq_or ℝ j.val with a|a <;> rw [a] <;> linarith [pf j]
  linarith only [t,le,mul_le_mul_of_nonneg_left u pb]

end
end CradleResolve

theorem spring_chain_resolvent_parity_comparison {n : ℕ} (pn : 1 ≤ n)
    {u v m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ} {G C σ c : ℝ}
    (V : CradleCuts.Spectral (fun i => u i^2) m k)
    (W : CradleCuts.Spectral (fun i => v i^2) M K)
    (u0 : u 0=0) (v0 : v 0=0)
    (pc : 1 ≤ C) (pg : 6400*C ≤ G)
    (sep : ∀ i j : Fin (n+1), i ≤ j → G*((j.val:ℝ)-i.val) ≤ u j-u i)
    (sep' : ∀ i j : Fin (n+1), i ≤ j → G*((j.val:ℝ)-i.val) ≤ v j-v i)
    (ss : σ^2=1) (common : ∀ j : Fin (n+1), (-1:ℝ)^j.val=σ → u j=v j)
    (short : ∀ j, |v j-u j| ≤ 4)
    (cost : ∀ i j : Fin (n+1), i ≤ j →
      |∑ l ∈ Finset.Icc i j, (v l-u l)| ≤ C*Real.sqrt ((j.val:ℝ)+1-i.val))
    (cp : 0<c)
    (scale : c*(W.p 0*CradleWave.P (fun i => v i^2))=V.p 0*CradleWave.P (fun i => u i^2))
    (a : ℝ) (pa : 0<a) (p : Polynomial ℝ) (dp : 2*p.natDegree ≤ n) :
    c*(∑ j, W.p j/(v j^2+a)*p.eval (v j^2)^2) ≤
      (4+Real.exp (4*C+256))*(∑ j, V.p j/(u j^2+a)*p.eval (u j^2)^2) := by
  let x := fun j => u j^2
  let y := fun j => v j^2
  have gp : 0 < G := by linarith
  have mu : StrictMono u := fun i j hij => sub_pos.mp (gp.trans_le (CradleOmit.spacing gp sep i j hij))
  have mv : StrictMono v := fun i j hij => sub_pos.mp (gp.trans_le (CradleOmit.spacing gp sep' i j hij))
  have pu (i) : 0 ≤ u i := by simpa only [u0] using mu.monotone (Fin.zero_le i)
  have pv (i) : 0 ≤ v i := by simpa only [v0] using mv.monotone (Fin.zero_le i)
  have hx : StrictMono x := fun i j h => (sq_lt_sq₀ (pu i) (pu j)).mpr (mu h)
  have hy : StrictMono y := fun i j h => (sq_lt_sq₀ (pv i) (pv j)).mpr (mv h)
  have x0 : x 0=0 := by simp [x,u0]
  have y0 : y 0=0 := by simp [y,v0]
  let f := CradleResolve.Z x V.p p a
  let g := fun j => c*CradleResolve.Z y W.p p a j
  have pf (j) : 0 ≤ f j :=
    mul_nonneg (div_nonneg (V.pp _).le (add_nonneg (sq_nonneg _) pa.le)) (sq_nonneg _)
  have pgg (j) : 0 ≤ g j := mul_nonneg cp.le
    (mul_nonneg (div_nonneg (W.pp _).le (add_nonneg (sq_nonneg _) pa.le)) (sq_nonneg _))
  have point (j : Fin (n+1)) (hj : (-1:ℝ)^j.val=σ) : g j ≤ 2*f j := by
    have same := common j hj
    have pos : 0 < CradleScale.scaleP y j :=
      prod_pos fun i hi =>
        abs_pos.mpr (sub_ne_zero.mpr (hy.injective.ne (Ne.symm (mem_erase.mp hi).1)))
    have r : c*W.p j=CradleScale.scaleP x j/CradleScale.scaleP y j*V.p j := by
      conv_rhs => rw [div_mul_eq_mul_div]
      rw [eq_div_iff pos.ne',mul_assoc,CradleScale.product_identity W pn y0 hy,
        scale,mul_comm (CradleScale.scaleP x j),CradleScale.product_identity V pn x0 hx]
    have e : |CradleScale.scaleP x j/CradleScale.scaleP y j-1| ≤ 96*C/G :=
      CradleOmit.prod_bound pn pu pc pg sep short cost j same
    have b : 96*C/G ≤ 1 := by rw [div_le_iff₀ gp];linarith
    have h : c*W.p j ≤ 2*V.p j := by
      rw [r]
      exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp e).2]) (V.pp j).le
    unfold g f CradleResolve.Z
    rw [show x j=y j by unfold x y;rw [same],←mul_assoc,←mul_assoc,
      ←mul_div_assoc,←mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h
      (add_nonneg (sq_nonneg _) pa.le)) (sq_nonneg _)
  let Dx := ∏ j, (x j+a)
  let Dy := ∏ j, (y j+a)
  have dx : 0 < Dx := prod_pos fun j _ => add_pos_of_nonneg_of_pos (sq_nonneg _) pa
  have dy : 0 < Dy := prod_pos fun j _ => add_pos_of_nonneg_of_pos (sq_nonneg _) pa
  have d : Dx ≤ Real.exp (4*C+256)*Dy := by
    apply CradleResolve.det u0 v0 pc pa
    · intro i j h
      have l : (i.val:ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from h)
      exact (le_mul_of_one_le_left (sub_nonneg.mpr l) (by linarith : 1 ≤ G)).trans (sep' _ _ h)
    · intro j;rw [abs_sub_comm];exact short _
    intro i j h
    rw [sum_sub_distrib,abs_sub_comm,←sum_sub_distrib];exact cost _ _ h
  let F := ∑ j : Fin (n+1), (-1:ℝ)^j.val*f j
  let H := ∑ j : Fin (n+1), (-1:ℝ)^j.val*g j
  have a1 : F*Dx = V.p 0*CradleWave.P x*(p.eval (-a))^2 :=
    CradleResolve.signed V hx x0 pa p dp
  have a2 : H*Dy = F*Dx := by
    have e : H=c*(∑ j : Fin (n+1), (-1:ℝ)^j.val*CradleResolve.Z y W.p p a j) := by
      unfold H g
      rw [mul_sum];exact sum_congr rfl fun j _ => mul_left_comm _ _ _
    rw [e,mul_assoc,show Dy=∏ j, (y j+a) from rfl,CradleResolve.signed W hy y0 pa p dp,
      ←mul_assoc,scale,a1]
  have fp : 0 ≤ F := nonneg_of_mul_nonneg_left (by
    rw [a1];exact mul_nonneg (mul_pos (V.pp _) (CradleWave.pp hx x0)).le (sq_nonneg _)) dx
  have hp : 0 ≤ H := nonneg_of_mul_nonneg_left (by rw [a2];exact mul_nonneg fp dx.le) dy
  have ub : H ≤ Real.exp (4*C+256)*F := by
    apply le_of_mul_le_mul_right _ dy
    rw [a2]
    exact (mul_le_mul_of_nonneg_left d fp).trans_eq (by ring)
  rw [mul_sum]
  exact CradleResolve.folded pf pgg (Real.exp_pos _).le ss point hp ub
