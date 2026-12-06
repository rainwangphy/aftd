import AFTD.Prelude

/-!
# dv_sp_log_elasticity_first_factor_mono

Topic: quantum_mechanics   Node: 2c4f4408adaf

Provenance: helper lemma.

The function -log(1-z²)/(2z) is strictly increasing for 0<z<1.
-/

theorem dv_sp_log_elasticity_first_factor_mono : StrictMonoOn (fun z : ℝ => -Real.log (1-z^2)/(2*z)) (Set.Ioo 0 1) := by
  have hderiv : ∀ x ∈ Set.Ioo 0 1,
      deriv (fun z : ℝ => -Real.log (1-z^2)/(2*z)) x
        = Real.log (1 - x^2) / (2*x^2) + 1/(1-x^2) := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    have h1 : 1 - x^2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hpoly : HasDerivAt (fun z : ℝ => 1-z^2) (-(2*x)) x := by
      change HasDerivAt ((fun _ : ℝ => (1:ℝ)) - (fun z : ℝ => z^2)) (-(2*x)) x
      simpa using ((hasDerivAt_const (x) (1:ℝ)).sub (hasDerivAt_pow 2 x))
    have hlog : HasDerivAt (fun z : ℝ => Real.log (1-z^2)) ((-(2*x))/(1-x^2)) x :=
      hpoly.log h1
    have hden : HasDerivAt (fun z : ℝ => 2*z) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2:ℝ)
    have hquot : HasDerivAt (fun z : ℝ => Real.log (1-z^2)/(2*z))
        ((((-(2*x))/(1-x^2)) * (2*x) - Real.log (1-x^2) * 2) / (2*x)^2) x :=
      hlog.div hden (by positivity)
    have hneg : HasDerivAt (-(fun z : ℝ => Real.log (1-z^2)/(2*z)))
        (-((((-(2*x))/(1-x^2)) * (2*x) - Real.log (1-x^2) * 2) / (2*x)^2)) x :=
      hquot.neg
    have hfun : (fun z : ℝ => -Real.log (1-z^2)/(2*z))
        = -(fun z : ℝ => Real.log (1-z^2)/(2*z)) := by
      ext z
      simp [neg_div]
    rw [hfun, hneg.deriv]
    field_simp [hx0, h1]
    ring
  have hpos : ∀ x ∈ Set.Ioo 0 1,
      0 < Real.log (1 - x^2) / (2*x^2) + 1/(1-x^2) := by
    intro x hx
    have hxpos : 0 < x := hx.1
    have hxlt : x < 1 := hx.2
    have hx2pos : 0 < x^2 := by positivity
    have h1pos : 0 < 1 - x^2 := by nlinarith [hxpos, hxlt]
    have h1ne : 1 - x^2 ≠ 0 := ne_of_gt h1pos
    have hrecpos : 0 < 1/(1-x^2) := by positivity
    have hlogineq : Real.log (1/(1-x^2)) ≤ 1/(1-x^2) - 1 :=
      Real.log_le_sub_one_of_pos hrecpos
    have hlogeq : Real.log (1/(1-x^2)) = - Real.log (1-x^2) := by
      rw [one_div, Real.log_inv]
    have hlog2 : -(x^2/(1-x^2)) ≤ Real.log (1-x^2) := by
      have h1 : -(1/(1-x^2) - 1) ≤ Real.log (1-x^2) := by
        calc
          -(1/(1-x^2) - 1) ≤ - Real.log (1/(1-x^2)) := by linarith
          _ = Real.log (1-x^2) := by linarith [hlogeq]
      have hcalc : -(1/(1-x^2) - 1) = -(x^2/(1-x^2)) := by
        field_simp [h1ne]
        ring
      linarith
    have hmul : (1 - x^2) * (-(x^2/(1-x^2))) ≤ (1 - x^2) * Real.log (1-x^2) :=
      mul_le_mul_of_nonneg_left hlog2 (le_of_lt h1pos)
    have hmulcalc : (1 - x^2) * (-(x^2/(1-x^2))) = -x^2 := by
      field_simp [h1ne]
    have hmain : 0 < (1 - x^2) * Real.log (1-x^2) + 2*x^2 := by
      nlinarith [hmul, hmulcalc, hx2pos]
    have hprod : (2*x^2*(1-x^2)) * (Real.log (1-x^2)/(2*x^2) + 1/(1-x^2))
        = (1-x^2)* Real.log (1-x^2) + 2*x^2 := by
      field_simp [ne_of_gt hx2pos, h1ne]
    have hdenpos : 0 < 2*x^2*(1-x^2) := by positivity
    have : 0 < (2*x^2*(1-x^2)) * (Real.log (1-x^2)/(2*x^2) + 1/(1-x^2)) := by
      rw [hprod]
      exact hmain
    exact pos_of_mul_pos_right this (le_of_lt hdenpos)
  have hcont : ContinuousOn (fun z : ℝ => -Real.log (1-z^2)/(2*z)) (Set.Ioo 0 1) := by
    have hpoly : ContinuousOn (fun z : ℝ => 1 - z^2) (Set.Ioo 0 1) := by fun_prop
    have hlog : ContinuousOn (fun z : ℝ => Real.log (1-z^2)) (Set.Ioo 0 1) := by
      apply hpoly.log
      intro x hx
      have : 0 < 1 - x^2 := by nlinarith [hx.1, hx.2]
      exact ne_of_gt this
    have hnum : ContinuousOn (fun z : ℝ => -Real.log (1-z^2)) (Set.Ioo 0 1) := hlog.neg
    apply ContinuousOn.div
    · exact hnum
    · fun_prop
    · intro x hx
      exact mul_ne_zero two_ne_zero (ne_of_gt hx.1)
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
  · exact hcont
  · intro x hx
    have hx' : x ∈ Set.Ioo 0 1 := by simpa [interior_Ioo] using hx
    rw [hderiv x hx']
    exact hpos x hx'
