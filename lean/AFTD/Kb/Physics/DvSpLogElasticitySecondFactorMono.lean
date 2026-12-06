import AFTD.Prelude

/-!
# dv_sp_log_elasticity_second_factor_mono

Topic: quantum_mechanics   Node: e67dbe7a90b7

Provenance: helper lemma.

The function (1-z)/log(2/(1+z)) is strictly increasing for 0<z<1.
-/

theorem dv_sp_log_elasticity_second_factor_mono : StrictMonoOn (fun z : ℝ => (1-z)/Real.log (2/(1+z))) (Set.Ioo 0 1) := by
  have hg : StrictAntiOn (fun t : ℝ => 2*t/((1+t)*Real.log (1+t))) (Set.Ioo (0:ℝ) 1) := by
    have hderiv : ∀ t : ℝ, 0 < t →
        HasDerivAt (fun t : ℝ => 2*t/((1+t)*Real.log (1+t)))
        (2*(Real.log (1+t) - t)/((1+t)^2 * (Real.log (1+t))^2)) t := by
      intro t ht
      have h1t : (1 + t) ≠ 0 := by positivity
      have hlog : Real.log (1+t) ≠ 0 := by
        have : 0 < Real.log (1+t) := Real.log_pos (by linarith)
        positivity
      have hd : (1+t)*Real.log (1+t) ≠ 0 := mul_ne_zero h1t hlog
      have hnum : HasDerivAt (fun t : ℝ => 2*t) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      have ha : HasDerivAt (fun t : ℝ => (1:ℝ) + t) 1 t := by
        simpa using (hasDerivAt_id t).const_add 1
      have hcomp : HasDerivAt (fun t : ℝ => Real.log (1+t)) ((1+t)⁻¹ * 1) t :=
        (Real.hasDerivAt_log h1t).comp t ha
      have hden : HasDerivAt (fun t : ℝ => (1+t)*Real.log (1+t))
          (1 * Real.log (1+t) + (1+t) * ((1+t)⁻¹ * 1)) t := ha.mul hcomp
      have hgd := hnum.div hden hd
      have hdv : (2 * ((1 + t) * Real.log (1 + t)) - 2 * t * (1 * Real.log (1 + t) + (1 + t) * ((1 + t)⁻¹ * 1))) /
          ((1 + t) * Real.log (1 + t)) ^ 2 = 2*(Real.log (1+t) - t)/((1+t)^2 * (Real.log (1+t))^2) := by
        field_simp
        ring
      rw [hdv] at hgd
      exact hgd
    have hcont : ContinuousOn (fun t : ℝ => 2*t/((1+t)*Real.log (1+t))) (Set.Ioo (0:ℝ) 1) := by
      apply DifferentiableOn.continuousOn (𝕜 := ℝ)
      intro t ht
      exact (hderiv t ht.1).differentiableAt.differentiableWithinAt
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) hcont ?_
    intro x hx
    rw [interior_Ioo] at hx
    have hx0 : 0 < x := hx.1
    rw [(hderiv x hx0).deriv]
    have h1x : 0 < 1 + x := by linarith
    have hlogpos : 0 < Real.log (1+x) := Real.log_pos (by linarith)
    have hlt : Real.log (1+x) < x := by
      have := Real.log_lt_sub_one_of_pos h1x (by linarith : (1+x) ≠ 1)
      linarith
    apply div_neg_of_neg_of_pos
    · nlinarith
    · positivity
  have heq : ∀ z : ℝ, 0 < z → z < 1 →
      (fun t : ℝ => 2*t/((1+t)*Real.log (1+t))) ((1-z)/(1+z)) = (1-z)/Real.log (2/(1+z)) := by
    intro z hz0 hz1
    have h1z : (1:ℝ) + z ≠ 0 := by linarith
    show 2*((1-z)/(1+z)) / ((1+((1-z)/(1+z)))*Real.log (1 + (1-z)/(1+z))) = (1-z)/Real.log (2/(1+z))
    have h1 : 1 + (1-z)/(1+z) = 2/(1+z) := by
      field_simp
      ring
    rw [h1]
    have hlogpos : 0 < Real.log (2/(1+z)) := by
      apply Real.log_pos
      rw [lt_div_iff₀ (by linarith : (0:ℝ) < 1+z)]
      linarith
    have h2 : (2:ℝ)/(1+z) ≠ 0 := by positivity
    have h3 : Real.log (2/(1+z)) ≠ 0 := by positivity
    field_simp
  intro x hx y hy hxy
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have hy0 : 0 < y := hy.1
  have hy1 : y < 1 := hy.2
  have htx : (1-x)/(1+x) ∈ Set.Ioo (0:ℝ) 1 := by
    constructor
    · apply div_pos <;> linarith
    · rw [div_lt_one (by linarith : (0:ℝ) < 1+x)]
      linarith
  have hty : (1-y)/(1+y) ∈ Set.Ioo (0:ℝ) 1 := by
    constructor
    · apply div_pos <;> linarith
    · rw [div_lt_one (by linarith : (0:ℝ) < 1+y)]
      linarith
  have hba : (1-y)/(1+y) < (1-x)/(1+x) := by
    rw [div_lt_div_iff₀ (by linarith : (0:ℝ) < 1+y) (by linarith : (0:ℝ) < 1+x)]
    nlinarith [hxy]
  have hanti := hg hty htx hba
  change (1-x)/Real.log (2/(1+x)) < (1-y)/Real.log (2/(1+y))
  rw [← heq x hx0 hx1, ← heq y hy0 hy1]
  exact hanti
