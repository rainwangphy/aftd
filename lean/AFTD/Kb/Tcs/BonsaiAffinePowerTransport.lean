import AFTD.Prelude
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Monomial
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_affine_power_transport

Topic: combinatorics   Node: cfcbc3ebdff8

Provenance: helper lemma. For OP-3598, arXiv:2612.18870, Conjecture 6.9 and Corollary 7.7, on repeated substitution with fixed background forests.

For increasing P and Q starting at one with common endpoint and polynomial weights C,D, if the difference of all weighted power integrals is affine in the exponent then equal levels have equal cumulative weight.
-/

open Polynomial
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
namespace BonsaiPush
open Set Filter MeasureTheory Polynomial
open scoped Topology Interval
noncomputable section
local notation "I" => Set.Icc (0:ℝ) 1

def mass (P W : ℝ[X]) (k : ℕ) := ∫ x in (0:ℝ)..1, W.eval x * (P.eval x)^k
def test (P W : ℝ[X]) (f : ℝ → ℝ) :=
  ∫ x in (0:ℝ)..1, W.eval x * (P.eval x - 1)^2 * f (P.eval x)

lemma idiff (P W : ℝ[X]) (k : ℕ) :
    test P W (fun x => x^k) = mass P W (k+2) - 2*mass P W (k+1) + mass P W k := by
  let g := fun (i : ℕ) (x : ℝ) => W.eval x * (P.eval x)^i
  have c (i : ℕ) : Continuous (g i) := W.continuous.mul (P.continuous.pow i)
  have a (i : ℕ) : IntervalIntegrable (g i) volume 0 1 := (c i).intervalIntegrable _ _
  have b : Continuous (fun x => 2 * g (k+1) x) := (continuous_const (y:=(2:ℝ))).mul (c (k+1))
  have e : (fun x => W.eval x * (P.eval x-1)^2 * (P.eval x)^k) =
      fun x => (g (k+2) x - 2*g (k+1) x) + g k x := by
    funext x
    unfold g
    ring
  unfold test
  rw [e,intervalIntegral.integral_add ((a _).sub (b.intervalIntegrable _ _)) (a _),
    intervalIntegral.integral_sub (a _) (b.intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  rfl

lemma itest (P Q W D : ℝ[X]) (u v : ℝ)
    (e : ∀ k : ℕ, mass P W k - mass Q D k = u + k * v) (H : ℝ[X]) :
    test P W (fun x => H.eval x) = test Q D (fun x => H.eval x) := by
  have a (P W H J : ℝ[X]) :
      test P W (fun x => (H+J).eval x) =
      test P W (fun x => H.eval x) + test P W (fun x => J.eval x) := by
    unfold test
    simp_rw [eval_add,mul_add]
    exact intervalIntegral.integral_add
      (((W.continuous.mul ((P.continuous.sub continuous_const).pow 2)).mul
        (H.continuous.comp P.continuous)).intervalIntegrable _ _)
      (((W.continuous.mul ((P.continuous.sub continuous_const).pow 2)).mul
        (J.continuous.comp P.continuous)).intervalIntegrable _ _)
  have b (P W : ℝ[X]) (k : ℕ) (r : ℝ) :
      test P W (fun x => (monomial k r).eval x) = r * test P W (fun x => x^k) := by
    unfold test
    rw [←intervalIntegral.integral_const_mul]
    congr 1
    funext x
    simp only [eval_monomial]
    ring
  induction H using Polynomial.induction_on' with
  | add H J ih ij => rw [a,a,ih,ij]
  | monomial k r =>
    rw [b,b,idiff,idiff]
    congr 1
    have x := e (k+2)
    have y := e (k+1)
    push_cast at x y
    linarith only [x,y,e k]

lemma cont_limit (P W : ℝ[X]) (α β : ℝ) (rangeP : ∀ x ∈ I, P.eval x ∈ Icc α β)
    (g : ℝ → ℝ) (cg : Continuous g) (B : ℕ → ℝ[X])
    (ap : ∀ n : ℕ, ∀ t ∈ Icc α β, |(B n).eval t - g t| < 1/((n:ℝ)+1)) :
    Tendsto (fun n => test P W (fun t => (B n).eval t)) atTop (𝓝 (test P W g)) := by
  let M := fun x => W.eval x * (P.eval x - 1)^2
  have cm : Continuous M := W.continuous.mul ((P.continuous.sub continuous_const).pow _)
  have f (n : ℕ) := cm.mul ((B n).continuous.comp P.continuous)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ:=volume) (fun x => |M x| * (1+|g (P.eval x)|))
    (Eventually.of_forall fun n => (f n).aestronglyMeasurable) ?_
    ((cm.abs.mul (continuous_const.add (cg.comp P.continuous).abs)).intervalIntegrable _ _) ?_
  · refine Eventually.of_forall fun n => Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    have e := ap n _ (rangeP x ⟨hx.1.le,hx.2⟩)
    rw [Real.norm_eq_abs,abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have m : (1:ℝ) / (n+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    linarith [abs_sub_abs_le_abs_sub ((B n).eval (P.eval x)) (g (P.eval x))]
  refine Eventually.of_forall fun x hx => ?_
  rw [Set.uIoc_of_le zero_le_one] at hx
  have t := rangeP x ⟨hx.1.le,hx.2⟩
  apply tendsto_const_nhds.mul
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun n => dist_nonneg)
    (fun n => by rw [Real.dist_eq]; exact (ap n _ t).le) tendsto_one_div_add_atTop_nhds_zero_nat)
def clip (s : ℝ) (n : ℕ) (t : ℝ) :=
  max 0 (min 1 (1+n*(s-t))) / ((t-1)^2 + 1/((n:ℝ)+1))

lemma clip_cont (s : ℝ) (n : ℕ) : Continuous (clip s n) := by
  unfold clip
  apply Continuous.div
  · fun_prop
  · fun_prop
  intro t
  positivity

lemma clip_limit (P W : ℝ[X]) (pm : StrictMonoOn (fun x => P.eval x) I) (p0 : P.eval 0 = 1)
    (y : ℝ) (hy : y ∈ I) :
    Tendsto (fun n => test P W (clip (P.eval y) n)) atTop (𝓝 (∫ x in (0:ℝ)..y, W.eval x)) := by
  rw [←intervalIntegral.integral_indicator hy]
  unfold test
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ:=volume) (fun x => |W.eval x|)
    (Eventually.of_forall fun n => ((W.continuous.mul ((P.continuous.sub continuous_const).pow _)).mul
      ((clip_cont _ n).comp P.continuous)).aestronglyMeasurable)
    ?_ (W.continuous.abs.intervalIntegrable _ _) ?_
  · refine Eventually.of_forall fun n => Eventually.of_forall fun x _ => ?_
    have a : 0 ≤ (P.eval x - 1)^2 := sq_nonneg _
    have b : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
    have h : (P.eval x-1)^2 * clip (P.eval y) n (P.eval x) ≤ 1 := by
      unfold clip
      rw [←mul_div_assoc,div_le_one (by positivity)]
      apply le_trans _ (le_add_of_nonneg_right b.le)
      simpa using mul_le_mul_of_nonneg_left
        (max_le zero_le_one (min_le_left 1 (1+(n:ℝ)*(P.eval y - P.eval x)))) a
    have u : 0 ≤ clip (P.eval y) n (P.eval x) := by unfold clip; positivity
    rw [Real.norm_eq_abs,mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg a u)]
    exact mul_le_of_le_one_right (abs_nonneg _) h
  refine Eventually.of_forall fun x hx => ?_
  rw [Set.uIoc_of_le zero_le_one] at hx
  have ix : x ∈ I := ⟨hx.1.le,hx.2⟩
  by_cases h : x ≤ y
  · rw [Set.indicator_of_mem (show x ∈ {x | x ≤ y} from h)]
    have pos : 0 < (P.eval x - 1)^2 := by
      have gt : P.eval 0 < P.eval x := pm (Set.left_mem_Icc.mpr zero_le_one) ix hx.1
      rw [p0] at gt
      exact pow_pos (sub_pos.mpr gt) 2
    have npos (n : ℕ) : 1 ≤ 1+(n:ℝ)*(P.eval y-P.eval x) :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (pm.monotoneOn ix hy h)))
    simp only [clip,min_eq_left (npos _),max_eq_right zero_le_one]
    have g : Tendsto (fun n : ℕ => (P.eval x-1)^2 + 1/((n:ℝ)+1)) atTop
        (𝓝 ((P.eval x-1)^2)) := by
      simpa using (tendsto_const_nhds (x:=(P.eval x-1)^2)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    have k := (tendsto_const_nhds (x:=W.eval x*(P.eval x-1)^2)).mul
      ((tendsto_const_nhds (x:=(1:ℝ))).div g pos.ne')
    simpa [mul_div_assoc,mul_assoc,pos.ne'] using k
  rw [Set.indicator_of_notMem (show x ∉ {x | x ≤ y} from h)]
  have e : 0 < P.eval x-P.eval y := sub_pos.mpr (pm hy ix (lt_of_not_ge h))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/(P.eval x-P.eval y)))] with n hn
  have t := (div_le_iff₀ e).mp hn
  have j : 1+(n:ℝ)*(P.eval y-P.eval x) ≤ 0 := by linarith
  simp [clip,max_eq_left ((min_le_right _ _).trans j)]
end
end BonsaiPush
open BonsaiPush Set Filter Topology

theorem bonsai_affine_power_transport (P Q C D : Polynomial ℝ)
    (pm : StrictMonoOn (fun x => P.eval x) (Set.Icc (0:ℝ) 1))
    (qm : StrictMonoOn (fun x => Q.eval x) (Set.Icc (0:ℝ) 1))
    (p0 : P.eval 0 = 1) (q0 : Q.eval 0 = 1) (top : P.eval 1 = Q.eval 1)
    (u v : ℝ) (eq : ∀ k : ℕ,
      (∫ x in (0:ℝ)..1, C.eval x * (P.eval x)^k) -
      (∫ x in (0:ℝ)..1, D.eval x * (Q.eval x)^k) = u + k * v) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, P.eval x = Q.eval y →
      (∫ t in (0:ℝ)..x, C.eval t) = ∫ t in (0:ℝ)..y, D.eval t := by
  intro x hx y hy hxy
  have rangeP (t) (ht : t ∈ Icc (0:ℝ) 1) : P.eval t ∈ Icc 1 (P.eval 1) :=
    ⟨p0 ▸ pm.monotoneOn (Set.left_mem_Icc.mpr zero_le_one) ht ht.1,
     pm.monotoneOn ht (Set.right_mem_Icc.mpr zero_le_one) ht.2⟩
  have rangeQ (t) (ht : t ∈ Icc (0:ℝ) 1) : Q.eval t ∈ Icc 1 (P.eval 1) := by
    rw [top]
    exact ⟨q0 ▸ qm.monotoneOn (Set.left_mem_Icc.mpr zero_le_one) ht ht.1,
     qm.monotoneOn ht (Set.right_mem_Icc.mpr zero_le_one) ht.2⟩
  have e (g : ℝ → ℝ) (cg : Continuous g) : test P C g = test Q D g := by
    choose B ap using (fun n : ℕ => exists_polynomial_near_of_continuousOn 1 (P.eval 1)
      g cg.continuousOn (1/((n:ℝ)+1)) (by positivity))
    have l := cont_limit P C _ _ rangeP g cg B ap
    have r := cont_limit Q D _ _ rangeQ g cg B ap
    exact tendsto_nhds_unique (l.congr' (Eventually.of_forall fun n =>
      itest P Q C D u v eq (B n))) r
  have l := clip_limit P C pm p0 x hx
  rw [hxy] at l
  exact tendsto_nhds_unique (l.congr' (Eventually.of_forall fun n =>
    e _ (clip_cont _ n))) (clip_limit Q D qm q0 y hy)
