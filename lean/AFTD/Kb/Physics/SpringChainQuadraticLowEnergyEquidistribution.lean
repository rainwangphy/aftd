import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainQuadraticLowModeDelocalization
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainQuadraticGapLower
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt
import AFTD.Kb.Tcs.C

/-!
# spring_chain_quadratic_low_energy_equidistribution

Topic: classical_mechanics   Node: fc92e8abcfb7

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Take n≥1, B≥16, s>0 and quadratic segment data b,d satisfying CradleSegment.Chain (2n) b, Flat n B b and Profile n b d. Let V be spectral data for mᵢ=dᵢ² and kᵢ=(s edge(b,d,i))². If 0<xⱼ≤(nsB)² then at every spring i, |n V.pⱼ (mᵢ vᵢⱼ²+xⱼ Fᵢⱼ²/kᵢ)−2| ≤ 1000(1/B²+√xⱼ/(nsB)+1/n), where Fᵢⱼ is the cumulative mass-weighted displacement through i.
-/

namespace CradleUniformity
open CradlePoint CradleSegment Finset
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {B : ℝ} {b : Seq}
theorem shape (pn : 1 ≤ n) (pb : 16 ≤ B) (g : Flat n B b)
    (i : ℕ) (p : 1 ≤ i) (h : i ≤ 2*n) :
    |b i^2-((n:ℝ)*B)^2| ≤ 2*(n:ℝ)^2 ∧ |b i| ≤ 2*((n:ℝ)*B) := by
  have np : (1:ℝ) ≤ n := by exact_mod_cast pn
  have ip : (1:ℝ) ≤ i := by exact_mod_cast p
  have ih : (i:ℝ) ≤ 2*n := by exact_mod_cast h
  constructor
  · rw [g i p h,abs_le]
    constructor <;> nlinarith [sq_nonneg ((i:ℝ)-n-1/2),
      mul_nonneg (sub_nonneg.mpr ip) (sub_nonneg.mpr ih)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [(flat_bounds pn pb g i p h).2,sq_nonneg ((n:ℝ)*B)]

theorem approx {a w v u : ℝ} (pa : |a^2-w^2| ≤ 2*(n:ℝ)^2) (ba : |a| ≤ 2*w)
    (hu : |u| ≤ v*w) (r t : ℝ) :
    |E a u r t - w^2*(r^2+t^2)| ≤ (2*(n:ℝ)^2+v*w^2)*(r^2+t^2) := by
  have e : |a*u| ≤ 2*w*(v*w) := by
    rw [abs_mul]
    exact mul_le_mul ba hu (abs_nonneg _) ((abs_nonneg _).trans ba)
  rw [E,show a^2*(r^2+t^2)-a*u*r*t-w^2*(r^2+t^2) =
    (a^2-w^2)*(r^2+t^2)-a*u*(r*t) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ r^2+t^2 by positivity),abs_mul r t]
  have q := sq_nonneg (|r|-|t|)
  rw [sub_sq,sq_abs,sq_abs] at q
  linarith only [mul_le_mul_of_nonneg_right pa (show 0 ≤ r^2+t^2 by positivity),
    mul_le_mul_of_nonneg_right e (mul_nonneg (abs_nonneg r) (abs_nonneg t)),
    mul_nonneg ((abs_nonneg _).trans e) q]

theorem per_site (pn : 1 ≤ n) (pb : 16 ≤ B) (g : Flat n B b)
    (r t : Fin n → ℝ) (u : ℝ) (q : u^2 ≤ ((n:ℝ)*B)^2) (v : ℝ)
    (pv : 0 ≤ v) (uv : |u| ≤ v*((n:ℝ)*B))
    (h : ∑ i, (r i^2+t i^2) ≤ 2)
    (bot : 2-64/(n:ℝ) ≤ ∑ i, (r i^2+t i^2))
    (e : ∀ i j : Fin n, i.val+1=j.val → b (2*i.val+2)*r j = b (2*i.val+1)*r i-u*t i)
    (w : ∀ i j : Fin n, i.val+1=j.val → b (2*j.val+1)*t j = b (2*i.val+2)*t i+u*r j)
    (l : Fin n) :
    |(n:ℝ)*(r l^2+t l^2)-2| ≤ 1000*(1/B^2+v+1/n) := by
  let Q := ((n:ℝ)*B)^2
  let W := fun i => r i^2+t i^2
  let P := fun i : Fin n => E (b (2*i.val+1)) u (r i) (t i)
  have y (i : Fin n) : (n:ℝ)*W i ≤ 64 := wave_bound pn pb g r t u q h e w i
  have np : 0 < (n:ℝ) := by exact_mod_cast pn
  have bp : 0 < B := by linarith
  have qp : 0 < Q := by unfold Q;positivity
  have adj (i j : Fin n) (ij : i.val+1=j.val) : |P j-P i| ≤ 256 := by
    unfold P
    rw [jump (e i j ij) (w i j ij)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (t i)),abs_of_nonneg (sq_nonneg (r j))]
    have a : |b (2*i.val+2)^2-b (2*i.val+1)^2| ≤ 2*(n:ℝ) :=
      diff g (2*i.val+1) (by omega) (by omega)
    have c : |b (2*j.val+1)^2-b (2*i.val+2)^2| ≤ 2*(n:ℝ) := by
      rw [show 2*j.val+1=2*i.val+2+1 by omega]
      exact diff g _ (by omega) (by omega)
    have yi := y i
    have yj := y j
    unfold W at yi yj
    linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (t i)),mul_le_mul_of_nonneg_right c
      (sq_nonneg (r j)),yi,yj,mul_nonneg np.le (sq_nonneg (r i)),mul_nonneg np.le (sq_nonneg (t j))]
  have ap (i : Fin n) :
      |(n:ℝ)*P i-n*Q*W i| ≤ (2*(n:ℝ)^2+v*Q)*64 := by
    obtain ⟨a,c⟩ := shape pn pb g (2*i.val+1) (by omega) (by omega)
    rw [mul_assoc (n:ℝ) Q,←mul_sub,abs_mul,abs_of_pos np]
    have z : |P i-Q*W i| ≤ (2*(n:ℝ)^2+v*Q)*W i := approx a c uv (r i) (t i)
    linarith only [mul_le_mul_of_nonneg_left z np.le,
      mul_le_mul_of_nonneg_left (y i) (show 0 ≤ 2*(n:ℝ)^2+v*Q by positivity)]
  have d (i j) : (n:ℝ)*W i - n*W j ≤ 800*(1/B^2+v) := by
    have a := across pn P (by norm_num) adj i j
    have b : Q*(1/B^2)=(n:ℝ)^2 := by unfold Q;field_simp
    apply le_of_mul_le_mul_left _ qp
    linarith only [mul_le_mul_of_nonneg_left a np.le,(abs_le.mp (ap i)).1,
      (abs_le.mp (ap j)).2,b,sq_nonneg (n:ℝ),mul_nonneg pv qp.le]
  have up := sum_le_sum (s:=univ) (fun j _ => d l j)
  have dn := sum_le_sum (s:=univ) (fun j _ => d j l)
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at up dn
  change ∑ i, W i ≤ 2 at h
  change 2-64/(n:ℝ) ≤ ∑ i, W i at bot
  change |(n:ℝ)*W l-2| ≤ _
  rw [abs_le]
  have b := mul_le_mul_of_nonneg_left bot np.le
  rw [mul_sub,mul_div_cancel₀ _ np.ne'] at b
  have ev := mul_nonneg np.le (show 0 ≤ 1/B^2+v by positivity)
  have nn : (n:ℝ)*(1/n)=1 := mul_div_cancel₀ _ np.ne'
  constructor <;> apply le_of_mul_le_mul_left _ np <;>
    linarith only [up,dn,b,mul_le_mul_of_nonneg_left h np.le,ev,nn]
end
end CradleUniformity

open Finset CradleSegment CradleScale
set_option maxHeartbeats 3000000

theorem spring_chain_quadratic_low_energy_equidistribution {n : ℕ}
    {B s : ℝ} {b d : ℕ → ℝ} (pn : 1 ≤ n) (pb : 16 ≤ B) (ps : 0 < s)
    (c : CradleSegment.Chain (2*n) b) (g : CradleSegment.Flat n B b)
    (f : CradleSegment.Profile n b d)
    {x : Fin (n+1) → ℝ}
    (V : CradleCuts.Spectral x (fun i => d i.val^2)
      (fun i => (s*CradleSegment.edge b d i.val)^2))
    (j : Fin (n+1)) (pj : 0 < x j) (low : x j ≤ ((n:ℝ)*s*B)^2) :
    ∀ i : Fin n,
      |(n:ℝ)*(V.p j*d i.val^2*(V.v i.castSucc j)^2 +
        V.p j*x j*(CradleScale.F V i j)^2/(s*CradleSegment.edge b d i.val)^2)-2| ≤
        1000*(1/B^2+Real.sqrt (x j)/((n:ℝ)*s*B)+1/n) := by
  let a := Real.sqrt (V.p j)
  let y := Real.sqrt (x j)
  let r := fun i : Fin n => a*d i.val*V.v i.castSucc j
  let t := fun i : Fin n => a*y*CradleScale.F V i j/(s*edge b d i.val)
  have wa : a^2 = V.p j := Real.sq_sqrt (V.pp j).le
  have wy : y^2 = x j := Real.sq_sqrt pj.le
  have pe (i : Fin n) : 0 < edge b d i.val :=
    mul_pos (f.pos _ i.isLt.le) (c.p _ (by omega) (by omega))
  have q : (y/s)^2 ≤ ((n:ℝ)*B)^2 := by
    rw [div_pow,wy,div_le_iff₀ (by positivity)]
    linarith only [low]
  have nr : (∑ i, r i^2) + V.v (Fin.last n) j*d (Fin.last n).val^2*V.v (Fin.last n) j*V.p j=1 := by
    have u := V.complete j j
    rw [if_pos rfl,Fin.sum_univ_castSucc,add_mul,sum_mul] at u
    have h : ∑ i, r i^2 = ∑ i : Fin n,
        V.v i.castSucc j*d i.castSucc.val^2*V.v i.castSucc j*V.p j := by
      refine sum_congr rfl fun i _ => ?_
      unfold r;rw [mul_pow,mul_pow,wa,Fin.val_castSucc];ring
    rw [h]
    exact u
  have et (i : Fin n) : t i^2=V.p j*x j*(CradleScale.F V i j)^2/(s*edge b d i.val)^2 := by
    unfold t;rw [div_pow,mul_pow,mul_pow,wa,wy]
  have np : 0 < (n:ℝ) := by exact_mod_cast pn
  have bp : 0 < B := by linarith
  have norm : ∑ i, (r i^2 + t i^2) ≤ 2 := by
    simp only [sum_add_distrib,et]
    linarith only [nr,CradlePoint.conserve V j pj,
      mul_nonneg (mul_nonneg (sq_nonneg (V.v (Fin.last n) j)) (sq_nonneg (d (Fin.last n).val))) (V.pp j).le]
  have bot : 2-64/(n:ℝ) ≤ ∑ i, (r i^2+t i^2) := by
    have y := (spring_chain_quadratic_low_mode_delocalization pn pb ps c g f V j pj low).1 (Fin.last n)
    have sm : V.v (Fin.last n) j*d (Fin.last n).val^2*V.v (Fin.last n) j*V.p j ≤ 64/(n:ℝ) := by
      rw [le_div_iff₀ np];linarith only [y]
    simp only [sum_add_distrib,et]
    linarith only [nr,sm,CradlePoint.conserve V j pj]
  have e (i l : Fin n) (h : i.val+1=l.val) :
      b (2*i.val+2)*r l=b (2*i.val+1)*r i-y/s*t i := by
    have d1 : d l.val*b (2*i.val+2)=edge b d i.val := by rw [←h,←f.adj _ i.isLt];rfl
    have d2 : d i.val*b (2*i.val+1)=edge b d i.val := rfl
    have a1 : l.castSucc = i.succ := Fin.ext h.symm
    have b1 : b (2*i.val+2)*r l = a*edge b d i.val*V.v i.succ j := by
      unfold r;rw [a1];linear_combination a*V.v i.succ j*d1
    have b2 : b (2*i.val+1)*r i = a*edge b d i.val*V.v i.castSucc j := by
      unfold r;linear_combination a*V.v i.castSucc j*d2
    rw [b1,b2]
    have ff := flux V i j
    rw [←wy] at ff
    refine Eq.trans (show a*edge b d i.val*V.v i.succ j =
       a*edge b d i.val*V.v i.castSucc j -
       a*((s*edge b d i.val)^2*(V.v i.castSucc j-V.v i.succ j))/(s^2*edge b d i.val) from ?_) ?_
    · have := pe i
      field_simp;ring
    rw [←ff]
    unfold t
    have := pe i
    field_simp
  have v (i l : Fin n) (h : i.val+1=l.val) :
      b (2*l.val+1)*t l=b (2*i.val+2)*t i+y/s*r l := by
    have d1 : edge b d i.val = d l.val*b (2*i.val+2) := by
      unfold edge;rw [←h, f.adj _ i.isLt]
    have b1 := c.p (2*l.val+1) (by omega) (by omega)
    have b2 := c.p (2*i.val+2) (by omega) (by omega)
    have d2 := f.pos _ l.isLt.le
    unfold t r
    rw [CradlePoint.step V j i l h,d1,edge,Fin.val_castSucc]
    field_simp
  have u : |y/s| ≤ y/((n:ℝ)*s*B)*((n:ℝ)*B) := by
    rw [abs_of_nonneg (by unfold y;positivity)]
    field_simp
    exact le_rfl
  intro i
  have h := CradleUniformity.per_site pn pb g r t (y/s) q (y/((n:ℝ)*s*B))
    (by unfold y;positivity) u norm bot e v i
  rw [et,show r i^2=V.p j*d i.val^2*(V.v i.castSucc j)^2 by unfold r;rw [mul_pow,mul_pow,wa]] at h
  exact h
