import AFTD.Prelude
import AFTD.Kb.Tcs.RainbowPathRecurrenceStability
import AFTD.Kb.Tcs.RainbowPathDifferenceBound
import AFTD.Kb.Tcs.RainbowPathDegreeVariance
import AFTD.Kb.Tcs.RainbowPathCenteredBudget
import AFTD.Kb.Tcs.RainbowPathMarginalCharge
import AFTD.Kb.Tcs.RainbowPathIntegrateEnds
import AFTD.Kb.Tcs.PathRainbowDensity
import AFTD.Kb.Tcs.IsColorProbabilityGraphon

/-!
# rainbow_path_large_palette_stability

Topic: combinatorics   Node: eb92f4e0a97c

Provenance: original. Related work: OP-4899, IN-4004. The palette question after Theorem A of arXiv:2612.51107, p. 2. Theorems A and B determine the equal-palette obstruction and the four-edge case. Here the bound is uniform over graphons and quantitative for every path length. The cutoff is only sufficient.

For natural m≥2 and q≥256 m^6 (1+4m(m^2+1))^2, let W be any q-colour probability graphon, a measurable symmetric distribution of the edge colour on the unit square. Write p_c(x) for the integral of W_c(x,y) over y in [0,1]. The rainbow density of the path on m edges plus one half of the integral over x in [0,1] of the sum over all colours c of (p_c(x)−1/q)^2 is at most the falling factorial (q)_m divided by q^m. Moreover the rainbow density itself equals (q)_m/q^m if and only if for Lebesgue-almost every x in [0,1], every colour c satisfies p_c(x)=1/q.
-/

set_option maxHeartbeats 1600000
set_option maxHeartbeats 1350000
namespace RP
open Finset MeasureTheory
variable {m q : ℕ} {W : Fin q → ℝ → ℝ → ℝ}

lemma regular_of_zero (hW : is_color_probability_graphon q W) (hq : 0 < q)
    (h : variance W = 0) :
    ∀ᵐ z ∂μ, ∀ i, deg W i z = 1/(q:ℝ) := by
  have hin : Integrable (fun z => energy (dev W z)) μ := by
    apply ((int_deg_sq_sum hW).sub' (integrable_const (1/(q:ℝ)))).congr
    filter_upwards [aeμ] with z hz
    exact (shift_energy (row W z) hq (sum_deg hW hz)).symm
  have z0 := (integral_eq_zero_iff_of_nonneg (fun z => en_nn (dev W z)) hin).mp h
  filter_upwards [z0] with z hz
  intro i
  change energy (dev W z) = 0 at hz
  have le : dev W z i ^ 2 ≤ energy (dev W z) :=
    single_le_sum (f:=fun j => dev W z j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
  rw [hz] at le
  exact sub_eq_zero.mp (show dev W z i = 0 by nlinarith)

lemma regular_rain (hW : is_color_probability_graphon q W) (hq : 0 < q)
    (h : ∀ᵐ z ∂μ, ∀ i, deg W i z = 1/(q:ℝ)) (hm : m ≤ q) :
    density W m = bench q m := by
  induction m with
  | zero =>
    rw [density,← (rain_base 0 hW).2]
    simp [R_zero,bench]
  | succ d ih =>
    have hd : d ≤ q := by omega
    rw [bench_succ hq hd,← ih hd,density,density,← (rain_right d hW).2,
      ← (rain_base d hW).2,← integral_const_mul]
    apply integral_congr_ae
    have ha : ∀ᵐ x ∂V d, ∀ c, deg W c (x (Fin.last d)) = 1/(q:ℝ) :=
      (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin (d+1) => μ) (i:=Fin.last d)).eventually h
    filter_upwards [ha] with x hx
    rw [R_snoc,R,mul_sum]
    refine sum_congr rfl fun f _ => ?_
    have eq : (∑ c ∈ univ \ univ.image f.val, row W (x (Fin.last d)) c) = rate q d := by
      simp only [row,hx,sum_const,nsmul_eq_mul,free_card,rate,Nat.cast_sub hd]
      field_simp
    rw [eq,mul_comm]

end RP
open MeasureTheory

theorem rainbow_path_large_palette_stability {m q : ℕ} (hm : 2 ≤ m)
    (hq : 256*m^6*(1+4*m*(m^2+1))^2 ≤ q)
    (W : Fin q → ℝ → ℝ → ℝ) (hW : is_color_probability_graphon q W) :
    path_rainbow_density m q W +
      (∫ x in Set.Icc (0:ℝ) 1, ∑ c : Fin q,
        ((∫ y in Set.Icc (0:ℝ) 1, W c x y) - 1/(q:ℝ))^2) / 2 ≤
          (q.descFactorial m : ℝ) / (q:ℝ)^m ∧
    (path_rainbow_density m q W = (q.descFactorial m : ℝ) / (q:ℝ)^m ↔
      ∀ᵐ x ∂volume.restrict (Set.Icc (0:ℝ) 1), ∀ c : Fin q,
        (∫ y in Set.Icc (0:ℝ) 1, W c x y) = 1/(q:ℝ)) := by
  have big := (RP.cutoff_large hm).1.trans_le hq
  have pos : 0 < q := by omega
  have bound := RP.scalar_stable m q hm hq (RP.density W) (RP.variance W)
    (RP.density_one hW) (RP.density_anti hW) (RP.variance_nn W)
    (RP.density_var hW pos) (fun _ hd hdq => RP.integral_estimate hW hd hdq)
  refine ⟨bound,?_,fun h => RP.regular_rain hW pos h big.le⟩
  intro h
  apply RP.regular_of_zero hW pos
  change RP.density W m = _ at h
  linarith only [bound,h,RP.variance_nn W]
