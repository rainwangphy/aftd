import AFTD.Prelude
import AFTD.Kb.Tcs.C

/-!
# op4040_powers_on_radial_nullspace

Topic: combinatorics   Node: 4f35a59367bd

Provenance: helper lemma. OP-4040. IN-2547. Mixed radial midpoint route for the distance potential question related to arXiv:2612.17520 and arXiv:2612.00830. Experiments 73075, 73090, 73124 and 73151.

Let a_i be positive, g_i and u_i real, and b any real number at most one. Impose sum u_i g_i = 0 only for b positive. Then b times the quadratic form at u of the matrix g_i g_j (a_i+a_j)^b is nonpositive.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace ShellPower
open Finset MeasureTheory Set
open scoped Real
variable {N : ℕ}

lemma interchange (μ : Measure ℝ) (u : Fin N → ℝ) (F : Fin N → Fin N → ℝ → ℝ)
    (hint : ∀ i j, Integrable (F i j) μ) :
    (∑ i, ∑ j, u i*u j*(∫ t, F i j t ∂μ)) =
      ∫ t, ∑ i, ∑ j, u i*u j*F i j t ∂μ := by
  have h (i j) : Integrable (fun t => u i*u j*F i j t) μ := (hint i j).const_mul _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => h i j)]
  simp_rw [integral_const_mul]

lemma inverse_power (a u : Fin N → ℝ) (ha : ∀ i, 0 < a i) (q : ℝ) (hq : 0 < q) :
    0 ≤ ∑ i, ∑ j, u i*u j*(a i+a j) ^ (-q) := by
  let F := fun i j (t : ℝ) => t^(q-1)*Real.exp (-((a i+a j)*t))
  have h (i j) : (∫ t in Ioi (0:ℝ), F i j t) = (a i+a j) ^ (-q) * Real.Gamma q := by
    unfold F
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hq (add_pos (ha i) (ha j)),
      one_div,Real.inv_rpow (add_pos (ha i) (ha j)).le,Real.rpow_neg (add_pos (ha i) (ha j)).le]
  have hg := Real.Gamma_pos_of_pos hq
  have hi (i j) : Integrable (F i j) (volume.restrict (Ioi 0)) := by
    apply Integrable.of_integral_ne_zero
    rw [h]
    exact (mul_pos (Real.rpow_pos_of_pos (add_pos (ha i) (ha j)) _) hg).ne'
  have z : 0 ≤ ∑ i, ∑ j, u i*u j*(∫ t in Ioi (0:ℝ), F i j t) := by
    rw [interchange _ u F hi]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    have ht' : 0 < t := ht
    change 0 ≤ ∑ i, ∑ j, u i*u j*F i j t
    trans t^(q-1)*(∑ i, u i*Real.exp (-(a i*t)))^2
    · exact mul_nonneg (Real.rpow_nonneg ht'.le _) (sq_nonneg _)
    apply le_of_eq
    rw [sq,sum_mul_sum]
    simp_rw [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold F
    rw [add_mul,neg_add,Real.exp_add]
    ring
  simp_rw [h,←mul_assoc,←sum_mul] at z
  exact nonneg_of_mul_nonneg_left z hg

lemma fractional (a u : Fin N → ℝ) (ha : ∀ i, 0 < a i)
    (b : ℝ) (hb : b ∈ Ioo (0:ℝ) 1) (hu : ∑ i, u i = 0) :
    (∑ i, ∑ j, u i*u j*(a i+a j)^b) ≤ 0 := by
  obtain ⟨μ,hμ⟩ := Real.exists_measure_rpow_eq_integral_rpowIntegrand₀₁ hb
  let F := fun i j (t : ℝ) => Real.rpowIntegrand₀₁ b t (a i+a j)
  have h (i j) := hμ (a i+a j) (add_pos (ha i) (ha j)).le
  have hi (i j) : Integrable (F i j) (μ.restrict (Ioi 0)) := (h i j).1
  have e (i j) : (a i+a j)^b = ∫ t in Ioi (0:ℝ), F i j t ∂μ := (h i j).2
  simp_rw [e]
  rw [interchange _ u F hi]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  have ht' : 0 < t := ht
  let c := fun i => t/2+a i
  have hpos := inverse_power c u (fun i => add_pos (by positivity) (ha i)) 1 (by norm_num)
  simp only [Real.rpow_neg_one] at hpos
  change (∑ i, ∑ j, u i*u j*F i j t) ≤ 0
  have he (i j) : F i j t = t ^ (b-1) - t^b * (c i+c j)⁻¹ := by
    unfold F
    rw [Real.rpowIntegrand₀₁_eq_sub hb.2.ne ht',show c i+c j = t+(a i+a j) by unfold c; ring]
  have split (i j) : u i*u j*F i j t = u i*u j*t^(b-1) - t^b*(u i*u j*(c i+c j)⁻¹) := by
    rw [he]; ring
  simp_rw [split,sum_sub_distrib]
  rw [show (∑ i, ∑ j, u i*u j*t^(b-1)) = 0 by
    simp_rw [←sum_mul,←mul_sum,hu,mul_zero,sum_const_zero,zero_mul]]
  rw [zero_sub]
  simp_rw [←mul_sum]
  exact neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg ht'.le b) hpos)
end ShellPower

open Finset in
theorem op4040_powers_on_radial_nullspace {N : ℕ} (a g u : Fin N → ℝ)
    (ha : ∀ i, 0 < a i) (b : ℝ) (hb : b ≤ 1)
    (h : 0 < b → ∑ i, u i*g i = 0) :
    b*(∑ i, ∑ j, u i*u j*(g i*g j*(a i+a j)^b)) ≤ 0 := by
  let v := fun i => u i*g i
  have e (i j) : u i*u j*(g i*g j*(a i+a j)^b) = v i*v j*(a i+a j)^b := by unfold v; ring
  simp_rw [e]
  rcases lt_trichotomy b 0 with hn|hz|hp
  · have h' := ShellPower.inverse_power a v ha (-b) (by linarith)
    rw [neg_neg] at h'
    exact mul_nonpos_of_nonpos_of_nonneg hn.le h'
  · rw [hz,zero_mul]
  have hv : ∑ i, v i=0 := h hp
  apply mul_nonpos_of_nonneg_of_nonpos hp.le
  rcases lt_or_eq_of_le hb with hlt|rfl
  · exact ShellPower.fractional a v ha b ⟨hp,hlt⟩ hv
  trans (∑ i, v i*a i)*(∑ j, v j) + (∑ i, v i)*(∑ j, v j*a j)
  · apply le_of_eq
    rw [sum_mul_sum,sum_mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [←sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [Real.rpow_one]
    ring
  simp [hv]
