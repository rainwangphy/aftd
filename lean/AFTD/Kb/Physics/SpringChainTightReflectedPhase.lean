import AFTD.Prelude
import AFTD.Kb.Physics.CradleTightWavePhase
import AFTD.Kb.Physics.CradleTightArcsineSlopes
import AFTD.Kb.Physics.SpringChainQuadraticReflectedPhase
import AFTD.Kb.Physics.CradleLocalPhaseTracking
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SpringChainQuadraticLowModeDelocalization
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.CradleArcsineSlopeControl
import AFTD.Kb.Physics.CradleQuadraticWavePhase
import AFTD.Kb.Tcs.C

/-!
# spring_chain_tight_reflected_phase

Topic: classical_mechanics   Node: cbec395d0d35

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three and the central quadratic segment.

For n≥10²¹ and 1.00005≤B≤1.00015 in the central quadratic chain, set aⱼ=(n/100)/(2b₂ⱼ₊₁). Each aⱼ belongs to [1/400,1]. For 0≤x≤1/2 the difference between the full derivative and the sum of complementary prefix derivatives is at most 640000 in magnitude. For the phases the difference is at most 640000x.
-/

open Finset
set_option maxHeartbeats 3500000
set_option maxRecDepth 3200
namespace CradleTightSym
open Real CradleSlope

lemma pair {s t a b x : ℝ} (ls : 3/4 ≤ s) (lt : 3/4 ≤ t)
    (pa : 1/400 ≤ a) (sa : a ≤ 1) (pb : 1/400 ≤ b) (sb : b ≤ 1)
    (ea : 2*a*s=1) (eb : 2*b*t=1) (px : 0 ≤ x) (sx : x ≤ 1/2) :
    |2*a*CradleSlope.factor a x-2*b*CradleSlope.factor b x| ≤ 32*|s^2-t^2| := by
  let u := s*√(1-(a*x)^2)
  let v := t*√(1-(b*x)^2)
  obtain ⟨ra,_,ha⟩ := CradleTightSlope.root pa sa px sx
  obtain ⟨rb,_,hb⟩ := CradleTightSlope.root pb sb px sx
  have lu : 3/8 ≤ u := by unfold u;nlinarith
  have lv : 3/8 ≤ v := by unfold v;nlinarith
  have pu : 0 < u := by linarith
  have pv : 0 < v := by linarith
  have hu : u^2 = s^2-x^2/4 := by
    unfold u
    rw [mul_pow,ha]
    linarith only [congrArg (fun w : ℝ => w^2*x^2) ea]
  have hv : v^2 = t^2-x^2/4 := by
    unfold v
    rw [mul_pow,hb]
    linarith only [congrArg (fun w : ℝ => w^2*x^2) eb]
  have da : 2*a*CradleSlope.factor a x*u=1 := by
    unfold CradleSlope.factor u
    rw [mul_assoc,←mul_assoc (1/_) s,div_mul_eq_mul_div,one_mul,div_mul_cancel₀ _ (by linarith)]
    exact ea
  have db : 2*b*CradleSlope.factor b x*v=1 := by
    unfold CradleSlope.factor v
    rw [mul_assoc,←mul_assoc (1/_) t,div_mul_eq_mul_div,one_mul,div_mul_cancel₀ _ (by linarith)]
    exact eb
  let d := 2*a*CradleSlope.factor a x-2*b*CradleSlope.factor b x
  have eq : d*(u*v*(u+v)) = -(s^2-t^2) := by
    unfold d
    linear_combination v*(u+v)*da - u*(u+v)*db - hu + hv
  have c : 1/32 ≤ u*v*(u+v) := by nlinarith [show 9/64 ≤ u*v by nlinarith]
  have h := congrArg abs eq
  rw [abs_mul,abs_neg,abs_of_pos (by positivity : 0 < u*v*(u+v))] at h
  change |d| ≤ _
  linarith only [h,mul_le_mul_of_nonneg_left c (abs_nonneg d)]

end CradleTightSym

theorem spring_chain_tight_reflected_phase {n : ℕ} {B : ℝ} {b : ℕ → ℝ}
    (pn : 10^21 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000) (c : CradleSegment.Chain (2*n) b)
    (g : CradleSegment.Flat n B b) :
    let a := fun j => (n:ℝ)/100/(2*b (2*j+1))
    let P := fun (i : ℕ) (x : ℝ) => ∑ j ∈ Finset.range i, 2*Real.arcsin (a j*x)
    let D := fun (i : ℕ) (x : ℝ) => ∑ j ∈ Finset.range i, 2*a j*(1/Real.sqrt (1-(a j*x)^2))
    (∀ j < n, 1/400 ≤ a j ∧ a j ≤ 1) ∧
      ∀ i ≤ n, ∀ x : ℝ, 0 ≤ x → x ≤ 1/2 →
        |D n x-D i x-D (n-i) x| ≤ 640000 ∧ |P n x-P i x-P (n-i) x| ≤ 640000*x := by
  intro a P D
  let t := fun j => CradlePhase.a b (n/100) (2*j+1)
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp : 0 < (n:ℝ)/100 := by positivity
  have tr (j) (hj : j < n) : 3/4 ≤ t j ∧ t j ≤ 200 := by
    have z := CradleTight.bonds pn pb sb c g (2*j+1) (by omega) (by omega)
    unfold t CradlePhase.a
    rw [le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith only [z.1,z.2.1,np]
  have idn (j) (hj : j < n) : 2*a j*t j=1 := by
    have q := c.p (2*j+1) (by omega) (by omega)
    unfold t a CradlePhase.a
    field_simp
  have ha (j) (hj : j < n) : 1/400 ≤ a j ∧ a j ≤ 1 := by
    obtain ⟨l,u⟩ := tr j hj
    have w : 0 < a j := by
      have q := c.p (2*j+1) (by omega) (by omega)
      unfold a
      positivity
    constructor <;> nlinarith [idn j hj]
  refine ⟨ha,?_⟩
  intro i hi
  have dif (j : ℕ) (hj : j < n) : |t (n-1-j)^2-t j^2| ≤ 20000/(n:ℝ) := by
    unfold t CradlePhase.a
    rw [CradleSegment.mirror c g (i:=2*(n-1-j)+1) (j:=2*j+2) (by omega) (by omega) (by omega),
      div_pow (b _),div_pow (b _),←sub_div,abs_div,abs_of_nonneg (sq_nonneg ((n:ℝ)/100)),
      div_le_div_iff₀ (by positivity) np]
    have l := CradlePoint.diff g (2*j+1) (by omega) (by omega)
    linarith only [mul_le_mul_of_nonneg_right l np.le]
  have drv (x : ℝ) (px : 0 ≤ x) (sx : x ≤ 1/2) :
      |D n x-D i x-D (n-i) x| ≤ 640000 := by
    let H := fun j => 2*a j*CradleSlope.factor (a j) x
    have h (j : ℕ) (hj : j ∈ range (n-i)) : |H (i+(n-i-1-j))-H j| ≤ 640000/(n:ℝ) := by
      have uj := mem_range.mp hj
      have sj : j < n := by omega
      have tj : n-1-j < n := by omega
      rw [show i+(n-i-1-j)=n-1-j by omega]
      apply (CradleTightSym.pair (tr _ tj).1 (tr _ sj).1 (ha _ tj).1 (ha _ tj).2
        (ha _ sj).1 (ha _ sj).2 (idn _ tj) (idn _ sj) px sx).trans
      rw [show 640000/(n:ℝ)=32*(20000/(n:ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left (dif j sj) (by norm_num)
    have eq := sum_range_add H i (n-i)
    rw [Nat.add_sub_of_le hi] at eq
    change |(∑ j ∈ range n, H j)-(∑ j ∈ range i, H j)-∑ j ∈ range (n-i), H j| ≤ _
    rw [eq,add_sub_cancel_left,← sum_range_reflect (fun j => H (i+j)) (n-i),←sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum h).trans
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hi,←mul_div_assoc,div_le_iff₀ np]
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  intro x px sx
  refine ⟨drv x px sx,?_⟩
  let f := fun z => P n z-P i z-P (n-i) z
  let d := fun z => D n z-D i z-D (n-i) z
  have hf (z : ℝ) (hz : z ∈ Set.Icc 0 x) : HasDerivAt f (d z) z := by
    have h (j) (hj : j ≤ n) : HasDerivAt (P j) (D j z) z :=
      ((cradle_tight_arcsine_slopes a ha j hj).2.2 z hz.1 (hz.2.trans sx)).1
    exact ((h n le_rfl).sub (h i hi)).sub (h _ (by omega))
  obtain ⟨z,hz,_,e⟩ := CradleTrack.mv px le_rfl hf 0 ⟨le_rfl,px⟩
  rw [show f 0=0 by simp [f,P],sub_zero,sub_zero] at e
  change |f x| ≤ _
  rw [e,abs_mul,abs_of_nonneg px]
  exact mul_le_mul_of_nonneg_right (drv z hz.1 (hz.2.trans sx)) px
