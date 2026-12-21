import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileDualOfContinuous

/-!
# coloring_profile_factor_cutoff

Topic: information   Node: 8236281bf10d

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

Take t≥4 and 0<C≤c, p>0 with tp^(t−1)≥1. Suppose R<1 and the function 1−p+p^t+t x²/(p C²) is at most x at R and at 1. For every z>0 with cz<1 satisfying all integer core inequalities, cz≤R.
-/

theorem coloring_profile_factor_cutoff {t c C : ℕ} {p z R : ℝ}
    (ht : 4 ≤ t) (hC : 0 < C) (hc : C ≤ c)
    (hp : 0 < p) (hopt : 1 ≤ t*p^(t-1)) (hR : R < 1)
    (hleft : 1-p+p^t+(t : ℝ)/(p*C^2)*R^2 ≤ R)
    (hright : 1-p+p^t+(t : ℝ)/(p*C^2) ≤ 1)
    (hz : 0 < z) (hcz : c*z < 1)
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1-((c : ℝ)-x)*z)^t) :
    (c : ℝ)*z ≤ R := by
  let x := (c : ℝ)*z
  let A := (t : ℝ)/(p*C^2)
  let r := 1-p+p^t
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hA : 0 < A := by unfold A; positivity
  have hu : x ≤ r+A*x^2 := by
    refine (ColoringSmall.radius ht hz hcz hp hopt hcore).trans ?_
    have hx : (C : ℝ)*z ≤ x := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hz.le
    have hi := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 2) hA.le
    rw [show A*((C : ℝ)*z)^2 = (t : ℝ)/p*z^2 by unfold A; field_simp] at hi
    exact add_le_add_right hi r
  by_contra! h
  have hx : R < x := h
  have hx' : x < 1 := hcz
  change r+A*R^2 ≤ R at hleft
  change r+A ≤ 1 at hright
  linarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hR.le),
    mul_le_mul_of_nonneg_right hleft (sub_nonneg.mpr hx'.le),
    mul_le_mul_of_nonneg_right hright (sub_nonneg.mpr hx.le),
    mul_pos hA (mul_pos (sub_pos.mpr hx) (mul_pos (sub_pos.mpr hx') (sub_pos.mpr hR)))]
