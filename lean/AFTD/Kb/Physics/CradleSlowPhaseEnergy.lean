import AFTD.Prelude
import AFTD.Kb.Physics.CradleCosineSquarePrefix

/-!
# cradle_slow_phase_energy

Topic: classical_mechanics   Node: f7837ae814b7

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. If Nτ≥10 telescope sin(2θⱼ+πτ)−sin(2θⱼ−πτ)=2cos(2θⱼ)sin(πτ). The mismatch per step is ≤τ/50 by the sine Lipschitz estimate. Use sin(πτ)≥τ/2 for 0≤τ≤4/5. For Nτ<10 sum over the first ⌈N/1000⌉ indices where |θ|≤1/2 by induction.

Let 0≤τ≤4/5. For a real phase starting at zero with each of its first N increments within τ/100 of πτ, the sum of squared cosines at 0 through N−1 is at least N/10000.
-/

open Finset
set_option maxHeartbeats 2600000
namespace CradleSlow
open Real
lemma lower {τ : ℝ} (pt : 0 ≤ τ) (st : τ ≤ 4/5) : τ/2 ≤ sin (π*τ) := by
  by_cases h : τ ≤ 1/2
  · have hs := le_sin_mul (show 0 ≤ 2*τ by positivity) (by linarith)
    rw [show π/2*(2*τ)=π*τ by ring] at hs
    linarith
  have hs := le_sin_mul (show 0 ≤ 2*(1-τ) by linarith) (by linarith)
  rw [show π/2*(2*(1-τ))=π-π*τ by ring,sin_pi_sub] at hs
  linarith

lemma local_bound (x y τ : ℝ) (h : |y-x-π*τ| ≤ τ/100) :
    2*sin (π*τ) + (sin (2*y-π*τ)-sin (2*x-π*τ)) - τ/50 ≤
      4*sin (π*τ)*cos x^2 := by
  have a := abs_sin_sub_sin_le (2*y-π*τ) (2*x+π*τ)
  rw [show 2*y-π*τ-(2*x+π*τ)=2*(y-x-π*τ) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at a
  have eq : sin (2*x+π*τ)-sin (2*x-π*τ) = 4*sin (π*τ)*cos x^2-2*sin (π*τ) := by
    rw [sin_add,sin_sub,cos_two_mul]
    ring
  linarith only [eq,(abs_le.mp a).2,h]
end CradleSlow

theorem cradle_slow_phase_energy {N : ℕ} {τ : ℝ}
    (pt : 0 ≤ τ) (st : τ ≤ 4/5) (θ : ℕ → ℝ) (z : θ 0 = 0)
    (step : ∀ j < N, |θ (j+1)-θ j-Real.pi*τ| ≤ τ/100) :
    (N:ℝ)/10000 ≤ ∑ j ∈ Finset.range N, Real.cos (θ j)^2 := by
  by_cases h : 10 ≤ (N:ℝ)*τ
  · have p : 0 < τ := pt.lt_of_ne (by intro e;rw [←e,mul_zero] at h;linarith)
    have l := CradleSlow.lower pt st
    let a := Real.sin (Real.pi*τ)
    let F := fun j : ℕ => Real.sin (2*θ j-Real.pi*τ)
    have m (j : ℕ) (hj : j ∈ range N) :
        2*a+(F (j+1)-F j)-τ/50 ≤ 4*a*Real.cos (θ j)^2 :=
      CradleSlow.local_bound _ _ _ (step j (mem_range.mp hj))
    have sm := sum_le_sum m
    rw [sum_sub_distrib,sum_add_distrib,sum_range_sub F,sum_const,sum_const,card_range,
      nsmul_eq_mul,nsmul_eq_mul,←mul_sum] at sm
    have x : -1 ≤ F N := Real.neg_one_le_sin _
    have y : F 0 ≤ 1 := Real.sin_le_one _
    have w : τ/2 ≤ a := l
    apply le_of_mul_le_mul_left _ (show 0 < 4*a by linarith)
    linarith only [sm,x,y,h,mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) N)]
  by_cases ne : N=0
  · simp [ne]
  have t (i : ℕ) (hi : i ≤ N) : |θ i| ≤ 5*τ*i := by
    induction i with
    | zero => simp [z]
    | succ i ih =>
      have d := step i hi
      have p := abs_le.mp (ih (by omega))
      have pi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le pt
      have pl := mul_nonneg Real.pi_pos.le pt
      push_cast
      rw [abs_le]
      rw [abs_le] at d
      constructor <;> linarith
  let k := N/1000+1
  have sk : k ≤ N := by unfold k;omega
  have b (j : ℕ) (hj : j ∈ range k) : (1:ℝ)/4 ≤ Real.cos (θ j)^2 := by
    have m := mem_range.mp hj
    have l : 1000*(j:ℝ) ≤ N := by
      exact_mod_cast (show 1000*j ≤ N by unfold k at m;omega)
    have f : |θ j| ≤ 1/2 := by
      linarith only [t j (by omega),mul_le_mul_of_nonneg_right l pt,h]
    have s := Real.abs_cos_sub_cos_le (θ j) 0
    rw [Real.cos_zero,sub_zero] at s
    nlinarith [(abs_le.mp s).1]
  have d := (sum_le_sum b).trans (sum_le_sum_of_subset_of_nonneg (range_mono sk)
    (fun _ _ _ => sq_nonneg _))
  rw [sum_const,card_range,nsmul_eq_mul] at d
  have k' : (N:ℝ) ≤ 1000*k := by
    exact_mod_cast (show N ≤ 1000*k by unfold k;omega)
  linarith [Nat.cast_nonneg (α:=ℝ) N]
