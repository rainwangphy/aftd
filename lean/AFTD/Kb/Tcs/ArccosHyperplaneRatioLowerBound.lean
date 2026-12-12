import AFTD.Prelude

/-!
# arccos_hyperplane_ratio_lower_bound

Topic: approximation   Node: 6aefef8ba167

Provenance: helper lemma. arXiv:2612.14603, A Self-Contained 4/5-Approximation for General Weighted MAX-SAT, Lemma 2.4, inequality (14), serving Theorem 1.1 (PR-2578)

For every real x with 0 ≤ x ≤ 1, (8784/10000) · x ≤ arccos(1 − 2x)/π.
-/

namespace In1850Arccos

theorem trig_taylor (x : ℝ) (hx : |x| ≤ 1) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320)| ≤ |x| ^ 10 * (11 / 36288000) ∧
    |Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880)| ≤ |x| ^ 10 * (11 / 36288000) := by
  have hn : ‖(x : ℂ) * Complex.I‖ ≤ 1 := by simpa using hx
  have h := Complex.exp_bound hn (n := 10) (by norm_num)
  have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, h2]; ring
  have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have h5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, h4]; ring
  have h6 : Complex.I ^ 6 = -1 := by rw [pow_succ, h5]; exact Complex.I_mul_I
  have h7 : Complex.I ^ 7 = -Complex.I := by rw [pow_succ, h6]; ring
  have h8 : Complex.I ^ 8 = 1 := by rw [pow_succ, h7]; simp
  have h9 : Complex.I ^ 9 = Complex.I := by rw [pow_succ, h8]; ring
  have e : Complex.exp ((x : ℂ) * Complex.I) - ∑ m ∈ Finset.range 10, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)
      = ((Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) : ℝ) : ℂ)
        + ((Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_pow, h2, h3, h4, h5, h6, h7, h8, h9]
    norm_num [Nat.factorial]
    ring
  rw [e] at h
  have hnorm : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  rw [hnorm] at h
  have hc : ((10 : ℕ).succ : ℝ) * (((10 : ℕ).factorial : ℝ) * ((10 : ℕ) : ℝ))⁻¹ = (11 / 36288000 : ℝ) := by
    norm_num [Nat.factorial]
  rw [hc] at h
  generalize Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) = a at h ⊢
  generalize Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) = b at h ⊢
  constructor
  · refine le_trans ?_ h
    have := Complex.abs_re_le_norm ((a : ℂ) + (b : ℂ) * Complex.I)
    simpa using this
  · refine le_trans ?_ h
    have := Complex.abs_im_le_norm ((a : ℂ) + (b : ℂ) * Complex.I)
    simpa using this

theorem cos_tangent (t t0 : ℝ) (ht : t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (ht0 : t0 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.cos t ≤ Real.cos t0 - Real.sin t0 * (t - t0) := by
  have hc := strictConcaveOn_cos_Icc.concaveOn
  rcases lt_trichotomy t t0 with h | h | h
  · have := hc.le_slope_of_hasDerivAt ht ht0 h (Real.hasDerivAt_cos t0)
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith
  · subst h; simp
  · have := hc.slope_le_of_hasDerivAt ht0 ht h (Real.hasDerivAt_cos t0)
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith

theorem numerics : Real.cos (8106 / 10000) ≤ 0.689065 ∧ Real.sin (8106 / 10000) ≤ 0.724702 ∧
    0.724699 ≤ Real.sin (8106 / 10000) := by
  obtain ⟨hc, hs⟩ := trig_taylor (8106 / 10000) (by rw [abs_le]; constructor <;> norm_num)
  rw [abs_le] at hc hs
  have ha : |(8106 / 10000 : ℝ)| = 8106 / 10000 := abs_of_pos (by norm_num)
  rw [ha] at hc hs
  refine ⟨?_, ?_, ?_⟩
  · have := hc.2; norm_num at this ⊢; linarith
  · have := hs.2; norm_num at this ⊢; linarith
  · have := hs.1; norm_num at this ⊢; linarith

theorem main (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (8784 / 10000 : ℝ) * x ≤ Real.arccos (1 - 2 * x) / Real.pi := by
  have hpi := Real.pi_pos
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.arccos (1 - 2 * x) := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by rw [hθ]; exact Real.arccos_nonneg _
  have hθπ : θ ≤ Real.pi := by rw [hθ]; exact Real.arccos_le_pi _
  have hcos : Real.cos θ = 1 - 2 * x := by rw [hθ]; exact Real.cos_arccos (by linarith) (by linarith)
  have hx : x = (1 - Real.cos θ) / 2 := by linarith
  rw [← hθ, le_div_iff₀ hpi, hx]
  rcases le_total θ (Real.pi / 2) with h | h
  · have h1 := Real.mul_le_sin (x := Real.pi / 2 - θ) (by linarith) (by linarith)
    rw [Real.sin_pi_div_two_sub] at h1
    have h2 : 2 / Real.pi * (Real.pi / 2 - θ) = 1 - 2 * θ / Real.pi := by field_simp
    rw [h2] at h1
    have h3 : (1 - Real.cos θ) * Real.pi ≤ 2 * θ := by
      have : 1 - Real.cos θ ≤ 2 * θ / Real.pi := by linarith
      calc (1 - Real.cos θ) * Real.pi ≤ 2 * θ / Real.pi * Real.pi := by gcongr
        _ = 2 * θ := by field_simp
    nlinarith
  · obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.pi - θ := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t ≤ Real.pi / 2 := by linarith
    have hcosθ : Real.cos θ = -Real.cos t := by
      rw [ht, Real.cos_pi_sub]; ring
    obtain ⟨hC, hS, hS'⟩ := numerics
    have htan := cos_tangent t (8106 / 10000) ⟨by linarith, ht1⟩ ⟨by linarith, by linarith⟩
    obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = Real.cos (8106 / 10000) := ⟨_, rfl⟩
    obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = Real.sin (8106 / 10000) := ⟨_, rfl⟩
    rw [← hCdef, ← hSdef] at htan
    rw [← hCdef] at hC
    rw [← hSdef] at hS hS'
    have hθt : θ = Real.pi - t := by linarith
    rw [hcosθ, hθt]
    -- goal: 8784/10000 * ((1 - -cos t)/2) * π ≤ π - t
    have hSπ : (0.724699 : ℝ) * 3.141592 ≤ S * Real.pi := by nlinarith
    have hSπ' : S * Real.pi ≤ (0.724702 : ℝ) * 3.141593 := by nlinarith
    have hE1 : (0.4392 : ℝ) * (1 + C + S * (8106 / 10000)) ≤ 1 := by nlinarith
    have hE2 : (0.4392 : ℝ) * (2 * (1 + C + S * (8106 / 10000)) - S * Real.pi) ≤ 1 := by nlinarith
    have hbound : (1 + Real.cos t) ≤ 1 + C - S * (t - 8106 / 10000) := by linarith
    have hkey : (0.4392 : ℝ) * (1 + C - S * (t - 8106 / 10000)) * Real.pi ≤ Real.pi - t := by
      by_cases hb : 0.4392 * (S * Real.pi) ≤ 1
      · nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ht1), mul_nonneg hpi.le (sub_nonneg.mpr hE2)]
      · have hb' : 1 ≤ 0.4392 * (S * Real.pi) := le_of_not_ge hb
        nlinarith [mul_nonneg (sub_nonneg.mpr hb') ht0, mul_nonneg hpi.le (sub_nonneg.mpr hE1)]
    calc (8784 / 10000 : ℝ) * ((1 - -Real.cos t) / 2) * Real.pi
        = 0.4392 * (1 + Real.cos t) * Real.pi := by ring
      _ ≤ 0.4392 * (1 + C - S * (t - 8106 / 10000)) * Real.pi := by gcongr
      _ ≤ Real.pi - t := hkey

end In1850Arccos

theorem arccos_hyperplane_ratio_lower_bound (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (8784 / 10000 : ℝ) * x ≤ Real.arccos (1 - 2 * x) / Real.pi := by
  exact In1850Arccos.main x hx0 hx1
