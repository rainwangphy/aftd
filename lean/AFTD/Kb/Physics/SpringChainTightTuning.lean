import AFTD.Prelude
import AFTD.Kb.Physics.CradleTightWavePhase
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual

/-!
# spring_chain_tight_tuning

Topic: classical_mechanics   Node: 32351a52afbc

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three and the central quadratic segment.

For n≥10²¹, 1.00005≤B≤1.00015 and a chain with the central quadratic profile, some s in [0.51,0.54] satisfies sπ=(1+(√2−1)/8) times the sum of the reciprocals of the n odd bonds.
-/

namespace CradleArc
open Real Finset
noncomputable section
set_option maxHeartbeats 2400000

theorem interval {n R b q : ℝ} (big : 10^21 ≤ n) (rn : n < R)
    (p : n/100 ≤ b) (hm : -n ≤ q) (hp : q+2 ≤ n)
    (eq : b^2 = R^2-(q+1/2)^2) :
    (999/1000)*(2/b) ≤ arcsin ((q+2)/R)-arcsin (q/R) ∧
    arcsin ((q+2)/R)-arcsin (q/R) ≤ (1001/1000)*(2/b) := by
  have pr : 0 < R := by linarith
  have pb : 0 < b := by linarith
  have l : q/R < (q+2)/R := (div_lt_div_iff_of_pos_right pr).mpr (by linarith)
  have x : -1 < q/R := (lt_div_iff₀ pr).mpr (by linarith)
  have y : (q+2)/R < 1 := (div_lt_iff₀ pr).mpr (by linarith)
  obtain ⟨z,⟨xz,zy⟩,e⟩ := exists_hasDerivAt_eq_slope arcsin
    (fun u => 1/Real.sqrt (1-u^2)) l Real.continuous_arcsin.continuousOn
    (by intro u hu; exact Real.hasDerivAt_arcsin (by linarith only [hu.1,x]) (by linarith only [hu.2,y]))
  have xp : -1 < z := x.trans xz
  have yp : z < 1 := zy.trans y
  have zz : 0 < 1-z^2 := by nlinarith
  let w := R * Real.sqrt (1-z^2)
  have pw : 0 < w := by unfold w; positivity
  have ws : w^2 = R^2-(z*R)^2 := by
    unfold w
    rw [mul_pow,Real.sq_sqrt zz.le];ring
  have xy : q < z*R := (div_lt_iff₀ pr).mp xz
  have yx : z*R < q+2 := (lt_div_iff₀ pr).mp zy
  have dw : |w^2-b^2| ≤ 4*n := by
    rw [ws,eq,show R^2-(z*R)^2-(R^2-(q+1/2)^2)=(q+1/2-z*R)*(q+1/2+z*R) by ring,abs_mul]
    have a : |q+1/2-z*R| ≤ 2 := abs_le.mpr (by constructor <;> linarith)
    have b : |q+1/2+z*R| ≤ 2*n := abs_le.mpr (by constructor <;> linarith)
    linarith only [mul_le_mul a b (abs_nonneg _) (by norm_num)]
  have small : 10^12*n ≤ b^2 := by
    linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ n/100) p 2,
      mul_le_mul_of_nonneg_right big (show 0≤n by linarith),show 0≤n by linarith]
  have w1 : 999/1000*w ≤ b := by
    apply le_of_sq_le_sq _ pb.le
    linarith only [abs_le.mp dw,small,big]
  have w2 : b ≤ 1001/1000*w := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [abs_le.mp dw,small,big]
  have ed := (div_eq_div_iff (by positivity : Real.sqrt (1-z^2) ≠ 0)
    (sub_ne_zero.mpr l.ne')).mp e
  have repr : arcsin ((q+2)/R)-arcsin (q/R) = 2/w := by
    rw [eq_div_iff pw.ne']
    unfold w
    rw [← mul_assoc,mul_right_comm]
    rw [← ed]
    field_simp
    <;> ring
  rw [repr,←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ pb pw,div_le_div_iff₀ pw pb]
  constructor <;> linarith only [w1,w2]

theorem endpoint {n R : ℝ} (big : 10^21 ≤ n) (rn : n < R) (sr : R ≤ 10002/10000*n) :
    π/2-1/40 ≤ arcsin (n/R) ∧ arcsin (n/R) ≤ π/2 := by
  refine ⟨?_,Real.arcsin_le_pi_div_two _⟩
  have z : Real.cos (1/40) ≤ 9998/10000 := by
    have a := Real.cos_bound (x:=1/40) (by norm_num)
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/40)] at a
    linarith only [abs_le.mp a]
  have h : Real.sin (π/2-1/40) ≤ n/R := by
    rw [Real.sin_pi_div_two_sub,le_div_iff₀ (by linarith)]
    linarith only [mul_le_mul_of_nonneg_right z (show 0≤R by linarith),sr,big]
  have w := Real.monotone_arcsin h
  rwa [Real.arcsin_sin (by linarith [Real.pi_gt_three]) (by linarith)] at w

end
end CradleArc

open Finset Real
set_option maxHeartbeats 3500000

theorem spring_chain_tight_tuning {n : ℕ} {B : ℝ} {b : ℕ → ℝ}
    (pn : 10^21 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000)
    (c : CradleSegment.Chain (2*n) b) (g : CradleSegment.Flat n B b) :
    ∃ s : ℝ, 51/100 ≤ s ∧ s ≤ 54/100 ∧
      s*Real.pi = (1+(Real.sqrt 2-1)/8)*(∑ j ∈ Finset.range n, 1/b (2*j+1)) := by
  have big : (10:ℝ)^21 ≤ n := by exact_mod_cast pn
  have np : 0 < (n:ℝ) := by linarith
  let R := Real.sqrt (((n:ℝ)*B)^2+1/4)
  have rs : R^2 = ((n:ℝ)*B)^2+1/4 := Real.sq_sqrt (by positivity)
  have rn : (n:ℝ) < R := by
    have h : (n:ℝ) ≤ (n:ℝ)*B := by nlinarith
    have : 0 ≤ R := by unfold R; positivity
    nlinarith only [rs,np,this,pow_le_pow_left₀ np.le h 2]
  have sr : R ≤ 10002/10000*(n:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    have p : 0 ≤ B := by linarith
    linarith only [rs,pow_le_pow_left₀ (mul_nonneg np.le p) (mul_le_mul_of_nonneg_left sb np.le) 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^21) big 2]
  let F := fun i : ℕ => Real.arcsin ((2*(i:ℝ)-n)/R)
  let X := fun i : ℕ => 1/b (2*i+1)
  have inc (i) (hi : i ∈ Finset.range n) :
      (999/1000*2)*X i ≤ F (i+1)-F i ∧ F (i+1)-F i ≤ (1001/1000*2)*X i := by
    have w := mem_range.mp hi
    have z : (i:ℝ)+1 ≤ n := by exact_mod_cast w
    have b1 := (CradleTight.bonds pn pb sb c g (2*i+1) (by omega) (by omega)).1
    have h := CradleArc.interval (q:=2*(i:ℝ)-n) big rn b1 (by linarith [(Nat.cast_nonneg (α:=ℝ) i)]) (by linarith) (by
      rw [g _ (by omega) (by omega),rs]
      push_cast;ring)
    unfold F X
    rw [Nat.cast_add,Nat.cast_one,show 2*((i:ℝ)+1)-n=2*i-n+2 by ring]
    simpa only [div_eq_mul_inv,one_mul,mul_assoc] using h
  have low := sum_le_sum (s:=range n) (fun i hi => (inc i hi).1)
  have high := sum_le_sum (s:=range n) (fun i hi => (inc i hi).2)
  rw [←mul_sum,sum_range_sub] at low
  rw [←mul_sum,sum_range_sub] at high
  have en : F n-F 0 = 2*arcsin ((n:ℝ)/R) := by
    simp only [F,Nat.cast_zero,mul_zero,zero_sub,show 2*(n:ℝ)-n=n by ring,neg_div,arcsin_neg]
    ring
  obtain ⟨lo,hi⟩ := CradleArc.endpoint big rn sr
  let Z := ∑ i ∈ range n, X i
  have lower : 49/100*π ≤ Z := by unfold Z;linarith only [high,en,lo,Real.pi_gt_three]
  have upper : Z ≤ 501/1000*π := by unfold Z;linarith only [low,en,hi,Real.pi_pos]
  let A := 1+(Real.sqrt 2-1)/8
  have a : 105/100 ≤ A := by
    unfold A
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have b : A ≤ 106/100 := by
    unfold A
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  refine ⟨A*Z/π,(le_div_iff₀ Real.pi_pos).mpr ?_,(div_le_iff₀ Real.pi_pos).mpr ?_,
    div_mul_cancel₀ _ Real.pi_ne_zero⟩
  · linarith only [mul_le_mul a lower (by positivity) (by linarith),Real.pi_pos]
  linarith only [mul_le_mul b upper (by linarith [Real.pi_pos]) (by norm_num),Real.pi_pos]
