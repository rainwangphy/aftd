import AFTD.Prelude

/-!
# op_2952_ccz_flower_poisson_secular_root_lower_bound

Topic: quantum_mechanics   Node: 63928f59551d

Provenance: helper lemma. Supporting lemma for OP-2952, bounding the secular root L(c) of arXiv:2506.20075

For every positive scaling parameter c > 0 and every positive real L > 0 satisfying the secular equation exp(-c) * (1 + 3*c^2/(4*L)) * (exp(3*c/4) + (3*c^2/16)/(L + (3*c/4)*exp(-3*c/4))) = 1, L is strictly greater than 3*c^2 / (4*(exp(c/4) - 1)).
-/

/-- Every positive solution L to the CCZ flower Poisson secular equation is strictly bounded below by 3*c^2 / (4*(exp(c/4) - 1)). -/
theorem op_2952_ccz_flower_poisson_secular_root_lower_bound
    (c : ℝ) (hc : 0 < c) (L : ℝ) (hL : 0 < L)
    (hroot : Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L)) *
      (Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) / (L + (3 * c / 4) * Real.exp (-3 * c / 4))) = 1) :
    3 * c ^ 2 / (4 * (Real.exp (c / 4) - 1)) < L := by
  have hc4 : 0 < c / 4 := by linarith
  have hexp_sub_one_pos : 0 < Real.exp (c / 4) - 1 := by
    rw [sub_pos]
    have : Real.exp 0 < Real.exp (c / 4) := Real.exp_lt_exp.mpr hc4
    rw [Real.exp_zero] at this
    exact this
  have h_pos_term : 0 < (3 * c ^ 2 / 16) / (L + (3 * c / 4) * Real.exp (-3 * c / 4)) := by
    have hnum : 0 < 3 * c ^ 2 / 16 := by positivity
    have hden : 0 < L + (3 * c / 4) * Real.exp (-3 * c / 4) := by positivity
    exact div_pos hnum hden
  have h_factor_pos : 0 < Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L)) := by positivity
  have h_strict : Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L)) * Real.exp (3 * c / 4) < 1 := by
    calc Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L)) * Real.exp (3 * c / 4)
      _ < Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L)) *
          (Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) / (L + (3 * c / 4) * Real.exp (-3 * c / 4))) := by
        exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ h_pos_term) h_factor_pos
      _ = 1 := hroot
  have h_exp_mul : Real.exp (-c) * Real.exp (3 * c / 4) = Real.exp (-c / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h_simp : Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L)) * Real.exp (3 * c / 4) =
      (1 + 3 * c ^ 2 / (4 * L)) * Real.exp (-c / 4) := by
    calc Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L)) * Real.exp (3 * c / 4)
      _ = (1 + 3 * c ^ 2 / (4 * L)) * (Real.exp (-c) * Real.exp (3 * c / 4)) := by ring
      _ = (1 + 3 * c ^ 2 / (4 * L)) * Real.exp (-c / 4) := by rw [h_exp_mul]
  rw [h_simp] at h_strict
  have h_mul_exp : 1 + 3 * c ^ 2 / (4 * L) < Real.exp (c / 4) := by
    have hpos : 0 < Real.exp (c / 4) := Real.exp_pos _
    have h1 := mul_lt_mul_of_pos_right h_strict hpos
    rw [one_mul] at h1
    have h2 : (1 + 3 * c ^ 2 / (4 * L)) * Real.exp (-c / 4) * Real.exp (c / 4) =
        1 + 3 * c ^ 2 / (4 * L) := by
      rw [mul_assoc, ← Real.exp_add]
      have : -c / 4 + c / 4 = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    rwa [h2] at h1
  have h_sub : 3 * c ^ 2 / (4 * L) < Real.exp (c / 4) - 1 := by
    linarith
  have h4L : 0 < 4 * L := by positivity
  have h4B : 0 < 4 * (Real.exp (c / 4) - 1) := by positivity
  rw [div_lt_iff₀ h4B]
  rw [div_lt_iff₀ h4L] at h_sub
  nlinarith
