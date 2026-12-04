import AFTD.Prelude

/-!
# op_2952_ccz_flower_poisson_secular_root_upper_bound

Topic: quantum_mechanics   Node: b54261413f9a

Provenance: helper lemma. Supporting lemma for OP-2952, bounding the secular root L(c) of arXiv:2506.20075

For every positive scaling parameter c > 0 and every positive real L > 0 satisfying the secular equation exp(-c) * (1 + 3*c^2/(4*L)) * (exp(3*c/4) + (3*c^2/16)/(L + (3*c/4)*exp(-3*c/4))) = 1, L is strictly less than 3*c^2*(1 + c/4) / (4*(Real.exp (c / 4) - (1 + c / 4))).
-/

/-- Every positive solution L to the CCZ flower Poisson secular equation is strictly bounded above by 3*c^2*(1 + c/4) / (4*(exp(c/4) - (1 + c/4))). -/
theorem op_2952_ccz_flower_poisson_secular_root_upper_bound
    (c : ℝ) (hc : 0 < c) (L : ℝ) (hL : 0 < L)
    (hroot : Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L)) *
      (Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) / (L + (3 * c / 4) * Real.exp (-3 * c / 4))) = 1) :
    L < 3 * c ^ 2 * (1 + c / 4) / (4 * (Real.exp (c / 4) - (1 + c / 4))) := by
  have hc4 : 0 < c / 4 := by linarith
  have hexp_sub_lin_pos : 0 < Real.exp (c / 4) - (1 + c / 4) := by
    rw [sub_pos]
    have hc4_ne : c / 4 ≠ 0 := hc4.ne'
    have := Real.add_one_lt_exp hc4_ne
    linarith
  have ha : 0 < 3 * c ^ 2 / 16 := by positivity
  have hden_pos : 0 < (3 * c / 4) * Real.exp (-3 * c / 4) := by positivity
  have hlt : (3 * c / 4) * Real.exp (-3 * c / 4) < L + (3 * c / 4) * Real.exp (-3 * c / 4) :=
    lt_add_of_pos_left _ hL
  have hdiv := div_lt_div_of_pos_left ha hden_pos hlt
  have h_eq : (3 * c ^ 2 / 16) / ((3 * c / 4) * Real.exp (-3 * c / 4)) = (c / 4) * Real.exp (3 * c / 4) := by
    have hring : -3 * c / 4 = -(3 * c / 4) := by ring
    rw [hring]
    have hexp_pos : Real.exp (-(3 * c / 4)) ≠ 0 := (Real.exp_pos _).ne'
    have hexp : Real.exp (-(3 * c / 4)) * Real.exp (3 * c / 4) = 1 := by
      rw [← Real.exp_add]
      have : -(3 * c / 4) + 3 * c / 4 = 0 := by ring
      rw [this, Real.exp_zero]
    have hc_ne : c ≠ 0 := hc.ne'
    field_simp
    rw [mul_assoc, hexp]
    norm_num
  rw [h_eq] at hdiv
  have h_sum_lt : Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) / (L + (3 * c / 4) * Real.exp (-3 * c / 4)) <
      (1 + c / 4) * Real.exp (3 * c / 4) := by
    calc Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) / (L + (3 * c / 4) * Real.exp (-3 * c / 4))
      _ < Real.exp (3 * c / 4) + (c / 4) * Real.exp (3 * c / 4) := add_lt_add_right hdiv _
      _ = (1 + c / 4) * Real.exp (3 * c / 4) := by ring
  have h_factor_pos : 0 < Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L)) := by positivity
  have h_strict : 1 < Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L)) * ((1 + c / 4) * Real.exp (3 * c / 4)) := by
    calc 1
      _ = Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L)) *
          (Real.exp (3 * c / 4) + (3 * c ^ 2 / 16) / (L + (3 * c / 4) * Real.exp (-3 * c / 4))) := hroot.symm
      _ < Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L)) * ((1 + c / 4) * Real.exp (3 * c / 4)) :=
        mul_lt_mul_of_pos_left h_sum_lt h_factor_pos
  have h_exp_mul : Real.exp (-c) * Real.exp (3 * c / 4) = Real.exp (-c / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h_simp : Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L)) * ((1 + c / 4) * Real.exp (3 * c / 4)) =
      (1 + 3 * c ^ 2 / (4 * L)) * (1 + c / 4) * Real.exp (-c / 4) := by
    calc Real.exp (-c) * (1 + 3 * c ^ 2 / (4 * L)) * ((1 + c / 4) * Real.exp (3 * c / 4))
      _ = (1 + 3 * c ^ 2 / (4 * L)) * (1 + c / 4) * (Real.exp (-c) * Real.exp (3 * c / 4)) := by ring
      _ = (1 + 3 * c ^ 2 / (4 * L)) * (1 + c / 4) * Real.exp (-c / 4) := by rw [h_exp_mul]
  rw [h_simp] at h_strict
  have h_mul_exp : Real.exp (c / 4) < (1 + 3 * c ^ 2 / (4 * L)) * (1 + c / 4) := by
    have hpos : 0 < Real.exp (c / 4) := Real.exp_pos _
    have h1 := mul_lt_mul_of_pos_right h_strict hpos
    rw [one_mul] at h1
    have h2 : (1 + 3 * c ^ 2 / (4 * L)) * (1 + c / 4) * Real.exp (-c / 4) * Real.exp (c / 4) =
        (1 + 3 * c ^ 2 / (4 * L)) * (1 + c / 4) := by
      rw [mul_assoc, ← Real.exp_add]
      have : -c / 4 + c / 4 = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    rwa [h2] at h1
  have h_sub : Real.exp (c / 4) - (1 + c / 4) < (3 * c ^ 2 * (1 + c / 4)) / (4 * L) := by
    have : (1 + 3 * c ^ 2 / (4 * L)) * (1 + c / 4) =
        (1 + c / 4) + (3 * c ^ 2 * (1 + c / 4)) / (4 * L) := by ring
    linarith
  have h4L : 0 < 4 * L := by positivity
  have h4B : 0 < 4 * (Real.exp (c / 4) - (1 + c / 4)) := by positivity
  rw [lt_div_iff₀ h4B]
  rw [lt_div_iff₀ h4L] at h_sub
  nlinarith
