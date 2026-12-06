import AFTD.Prelude

/-!
# dv_sp_schmidt_loss_derivative

Topic: quantum_mechanics   Node: 856f33bd6b86

Provenance: helper lemma.

For positive x, the derivative of -log((1+sqrt(1-exp(-2x)))/2) is -(1-z)/z, where z=sqrt(1-exp(-2x)).
-/

theorem dv_sp_schmidt_loss_derivative (x : ℝ) (hx : 0 < x) : HasDerivAt (fun t : ℝ => -Real.log ((1+Real.sqrt (1-Real.exp (-2*t)))/2)) (-(1-Real.sqrt (1-Real.exp (-2*x)))/Real.sqrt (1-Real.exp (-2*x))) x := by
  set z : ℝ := Real.sqrt (1 - Real.exp (-2*x)) with hzdef
  have hpos : 0 < 1 - Real.exp (-2*x) := by
    have hneg : -2*x < 0 := by linarith
    have hlt : Real.exp (-2*x) < 1 := Real.exp_lt_one_iff.mpr hneg
    linarith
  have hzpos : 0 < z := by
    rw [hzdef]
    exact Real.sqrt_pos.mpr hpos
  have hzne : z ≠ 0 := ne_of_gt hzpos
  have h1z : 1 + z ≠ 0 := by positivity
  have hz2 : z^2 = 1 - Real.exp (-2*x) := by
    rw [hzdef]
    exact Real.sq_sqrt (le_of_lt hpos)
  have h1 : HasDerivAt (fun t : ℝ => -2 * t) (-2) x := by
    simpa using (hasDerivAt_id x).const_mul (-2)
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-2*t)) (Real.exp (-2*x) * (-2)) x := h1.exp
  have h3' : HasDerivAt (fun t : ℝ => 1 - Real.exp (-2*t)) (0 - Real.exp (-2*x) * (-2)) x :=
    (hasDerivAt_const x 1).sub h2
  have h3 : HasDerivAt (fun t : ℝ => 1 - Real.exp (-2*t)) (2 * Real.exp (-2*x)) x := by
    convert h3' using 1
    ring
  have h4 : HasDerivAt (fun t : ℝ => Real.sqrt (1 - Real.exp (-2*t))) ((2 * Real.exp (-2*x))/(2*z)) x := by
    have hs := h3.sqrt (ne_of_gt hpos)
    simpa [hzdef] using hs
  have h4' : HasDerivAt (fun t : ℝ => Real.sqrt (1 - Real.exp (-2*t))) (Real.exp (-2*x)/z) x := by
    convert h4 using 1
    field_simp [hzne]
  have h5 : HasDerivAt (fun t : ℝ => (1 + Real.sqrt (1 - Real.exp (-2*t)))/2) ((Real.exp (-2*x)/z)/2) x := by
    exact (h4'.const_add 1).div_const 2
  have hgne : (1 + z)/2 ≠ 0 := by positivity
  have h6 : HasDerivAt (fun t : ℝ => Real.log ((1 + Real.sqrt (1 - Real.exp (-2*t)))/2)) (((Real.exp (-2*x)/z)/2)/((1+z)/2)) x := by
    have hs := h5.log hgne
    simpa [hzdef] using hs
  have h7 := h6.neg
  convert h7 using 1
  · rfl
  · rfl
  · ext t
    simp
  · have hexp : Real.exp (-2*x) = 1 - z^2 := by linarith
    rw [hexp]
    field_simp [hzne, h1z]
    ring
