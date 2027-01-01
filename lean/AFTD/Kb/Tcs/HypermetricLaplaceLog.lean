import AFTD.Prelude

/-!
# hypermetric_laplace_log

Topic: combinatorics   Node: e36e4529c9dc

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

Let x be a strictly positive real function on any index type I. If a continuous real linear functional on the product ℝᴵ vanishes on constants and is nonnegative on exp(−tx) for every t>0, then it is nonpositive on log x.
-/

open Filter Topology Finset in
theorem hypermetric_laplace_log {I : Type*} (x : I → ℝ) (hx : ∀ i, 0 < x i)
    (L : (I → ℝ) →L[ℝ] ℝ) (zero : L (fun _ => 1) = 0)
    (h : ∀ t : ℝ, 0 < t → 0 ≤ L (fun i => Real.exp (-t * x i))) :
    L (fun i => Real.log (x i)) ≤ 0 := by
  have step (t : ℝ) (ht : 0 < t) :
      L (fun i => Real.log ((1 - Real.exp (-t*x i))/t)) ≤ 0 := by
    let g (n : ℕ) (i : I) := Real.exp (-t*x i) ^ (n+1) / ((n:ℝ)+1)
    have lim : Tendsto (fun m => ∑ k ∈ range m, g k) atTop
        (𝓝 (fun i => - Real.log (1 - Real.exp (-t*x i)))) := by
      refine tendsto_pi_nhds.mpr (fun i => ?_)
      have small : |Real.exp (-t*x i)| < 1 := by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (hx _)
      simpa only [Finset.sum_apply, g] using
        (Real.hasSum_pow_div_log_of_abs_lt_one small).tendsto_sum_nat
    have hg (n : ℕ) : 0 ≤ L (g n) := by
      have e : g n = ((n:ℝ)+1)⁻¹ • (fun i => Real.exp (-(((n:ℝ)+1)*t)*x i)) := by
        funext i
        simp only [g, Pi.smul_apply, smul_eq_mul,div_eq_inv_mul]
        rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one]
        congr 2
        ring
      rw [e,map_smul,smul_eq_mul]
      exact mul_nonneg (by positivity) (h _ (by positivity))
    have bound : 0 ≤ L (fun i => - Real.log (1 - Real.exp (-t*x i))) :=
      ge_of_tendsto (L.continuous.continuousAt.tendsto.comp lim) (Eventually.of_forall fun m => by
        dsimp only [Function.comp_apply]
        rw [map_sum]
        exact sum_nonneg fun k _ => hg k)
    have id : (fun i => Real.log ((1 - Real.exp (-t*x i))/t)) =
        -(fun i => -Real.log (1 - Real.exp (-t*x i))) - Real.log t • (fun _ : I => (1:ℝ)) := by
      funext i
      have pos : Real.exp (-t*x i) < 1 := Real.exp_lt_one_iff.mpr
        (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (hx _))
      rw [Real.log_div (sub_pos.mpr pos).ne' ht.ne']
      simp
    rw [id,map_sub,map_neg,map_smul,zero,smul_zero,sub_zero]
    exact neg_nonpos.mpr bound
  have lim : Tendsto (fun t : ℝ => fun i => Real.log ((1 - Real.exp (-t*x i))/t))
      (𝓝[>] 0) (𝓝 (fun i => Real.log (x i))) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t*x i)) (x i) 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).neg.mul_const (x i)).exp.const_sub 1)
    have hd' : Tendsto (fun t : ℝ => (1 - Real.exp (-t*x i))/t) (𝓝[>] 0) (𝓝 (x i)) := by
      simpa [div_eq_inv_mul] using hd.tendsto_slope_zero_right
    exact hd'.log (hx i).ne'
  exact le_of_tendsto (L.continuous.continuousAt.tendsto.comp lim)
    (eventually_mem_nhdsWithin.mono fun t ht => step t ht)
