import AFTD.Prelude
import AFTD.Kb.Physics.K2mRandomizedNegativity
import AFTD.Kb.Physics.K2mHalfNegativityBounds

/-!
# op_2960_k2m_half_success_negativity_scaling_limit

Topic: quantum_mechanics   Node: 7be36a9dc2ee

Provenance: original. Related work: arXiv:2506.20075 Section VIII

At gate success probability p = 1/2, the scaled bipartite negativity 2^(m/2) * k2m_randomized_negativity m (1/2) of the randomized graph state of K_{2,m} converges to sqrt(3)/4 as m tends to infinity.
-/

open Filter Topology

/-- Asymptotic scaling limit of K_{2,m} randomized graph state negativity at p = 1/2. -/
theorem op_2960_k2m_half_success_negativity_scaling_limit :
    Filter.Tendsto (fun m : ℕ => (2 : ℝ) ^ ((m : ℝ) / 2) * k2m_randomized_negativity m (1 / 2))
      Filter.atTop (nhds (Real.sqrt 3 / 4)) := by
  have lim : Tendsto (fun m : ℕ => 1/(2:ℝ)^m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have scale (m : ℕ) : (2:ℝ)^((m:ℝ)/2) = Real.sqrt (2^m) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  have h (m : ℕ) (b : ℝ) :
      (2:ℝ)^((m:ℝ)/2) * ((Real.sqrt (3*(2^m-1))+b)/(4*2^m)) =
        (Real.sqrt (3*(1-1/2^m))+b*Real.sqrt (1/2^m))/4 := by
    have p : (0:ℝ) < 2^m := by positivity
    have q : (0:ℝ) < Real.sqrt (2^m) := Real.sqrt_pos.mpr p
    rw [scale, show (3:ℝ)*(1-1/2^m)=3*(2^m-1)/2^m by field_simp,
      Real.sqrt_div' _ p.le,Real.sqrt_div' _ p.le,Real.sqrt_one]
    field_simp
    rw [Real.sq_sqrt p.le]
  have bounds (b : ℝ) :
      Tendsto (fun m : ℕ => (2:ℝ)^((m:ℝ)/2) * ((Real.sqrt (3*(2^m-1))+b)/(4*2^m)))
        atTop (𝓝 (Real.sqrt 3 / 4)) := by
    simp only [h]
    simpa using ((((lim.const_sub 1).const_mul 3).sqrt.add (lim.sqrt.const_mul b)).div_const 4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (bounds (-1)) (bounds 1) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    exact mul_le_mul_of_nonneg_left (by simpa only [sub_eq_add_neg] using
      (k2m_half_negativity_bounds m hm).1) (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  exact mul_le_mul_of_nonneg_left (k2m_half_negativity_bounds m hm).2 (by positivity)
