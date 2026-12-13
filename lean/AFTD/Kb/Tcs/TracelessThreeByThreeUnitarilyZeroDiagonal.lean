import AFTD.Prelude

/-!
# traceless_three_by_three_unitarily_zero_diagonal

Topic: quantum   Node: f21afee685a5

Provenance: formalization of a published result. Source: Classical: every complex square matrix of trace zero is unitarily similar to a matrix with zero diagonal (Matrix Analysis, 2nd edition, Section 2.2, Problem 3). Special case of 3 by 3 matrices; the proof here is by three explicit plane rotations instead of convexity of the numerical range.

For every complex matrix C : Matrix (Fin 3) (Fin 3) ℂ with trace 0 there exists U : Matrix (Fin 3) (Fin 3) ℂ with Uᴴ * U = 1 (ᴴ the conjugate transpose) such that every diagonal entry (Uᴴ * C * U) a a is 0, for a : Fin 3.
-/

theorem in1920b_phase (p p' : ℂ) :
    ∃ u : ℂ, (starRingEnd ℂ) u * u = 1 ∧ (u * p + (starRingEnd ℂ) u * p').im = 0 := by
  have hgen : ∀ u : ℂ, (u * p + (starRingEnd ℂ) u * p').im = (u * (p - (starRingEnd ℂ) p')).im := by
    intro u
    simp [Complex.mul_im, Complex.sub_re, Complex.sub_im]
    ring
  by_cases hv : p - (starRingEnd ℂ) p' = 0
  · refine ⟨1, by simp, ?_⟩
    rw [hgen, hv]; simp
  · have hn : 0 < Complex.normSq (p - (starRingEnd ℂ) p') := Complex.normSq_pos.mpr hv
    have hs := Real.mul_self_sqrt hn.le
    have hs0 : Real.sqrt (Complex.normSq (p - (starRingEnd ℂ) p')) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
    have hc2 : (Real.sqrt (Complex.normSq (p - (starRingEnd ℂ) p')))⁻¹ * (Real.sqrt (Complex.normSq (p - (starRingEnd ℂ) p')))⁻¹
        * Complex.normSq (p - (starRingEnd ℂ) p') = 1 := by
      nth_rewrite 3 [← hs]
      field_simp
    generalize (Real.sqrt (Complex.normSq (p - (starRingEnd ℂ) p')))⁻¹ = c at hc2
    generalize p - (starRingEnd ℂ) p' = v at hc2 hgen
    refine ⟨(starRingEnd ℂ) v * (c : ℂ), ?_, ?_⟩
    · have h1 : (starRingEnd ℂ) ((starRingEnd ℂ) v * (c : ℂ)) * ((starRingEnd ℂ) v * (c : ℂ))
          = ((c * c * Complex.normSq v : ℝ) : ℂ) := by
        simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
        push_cast
        rw [← Complex.mul_conj v]; ring
      rw [h1, hc2]; simp
    · rw [hgen]
      have h2 : (starRingEnd ℂ) v * (c : ℂ) * v = ((Complex.normSq v * c : ℝ) : ℂ) := by
        push_cast
        rw [← Complex.mul_conj v]; ring
      rw [h2]; exact Complex.ofReal_im _

theorem in1920b_rot (C : Matrix (Fin 3) (Fin 3) ℂ) (r : ℝ) (hr : 0 ≤ r)
    (h : C 0 0 = -(r : ℂ) * C 1 1) :
    ∃ V : Matrix (Fin 3) (Fin 3) ℂ, V.conjTranspose * V = 1 ∧
      (V.conjTranspose * C * V) 0 0 = 0 ∧ (V.conjTranspose * C * V) 2 2 = C 2 2 := by
  have gen : ∀ a b : ℂ, (starRingEnd ℂ) a * a + (starRingEnd ℂ) b * b = 1 →
      (starRingEnd ℂ) a * (C 0 0 * a + C 0 1 * b) + (starRingEnd ℂ) b * (C 1 0 * a + C 1 1 * b) = 0 →
      ∃ V : Matrix (Fin 3) (Fin 3) ℂ, V.conjTranspose * V = 1 ∧
        (V.conjTranspose * C * V) 0 0 = 0 ∧ (V.conjTranspose * C * V) 2 2 = C 2 2 := by
    intro a b hab hk
    refine ⟨!![a, -(starRingEnd ℂ) b, 0; b, (starRingEnd ℂ) a, 0; 0, 0, 1], ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, Matrix.conjTranspose_apply] <;>
        first | linear_combination hab | ring
    · simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply]
      linear_combination hk
    · simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply]
  by_cases hβ : C 1 1 = 0
  · exact gen 1 0 (by simp) (by simp [h, hβ])
  · obtain ⟨u, hu, him⟩ := in1920b_phase (C 0 1 * (starRingEnd ℂ) (C 1 1)) (C 1 0 * (starRingEnd ℂ) (C 1 1))
    have hN : 0 < Complex.normSq (C 1 1) := Complex.normSq_pos.mpr hβ
    obtain ⟨ρ0, hρ0⟩ : ∃ ρ0 : ℝ, u * (C 0 1 * (starRingEnd ℂ) (C 1 1)) + (starRingEnd ℂ) u * (C 1 0 * (starRingEnd ℂ) (C 1 1)) = (ρ0 : ℂ) :=
      ⟨(u * (C 0 1 * (starRingEnd ℂ) (C 1 1)) + (starRingEnd ℂ) u * (C 1 0 * (starRingEnd ℂ) (C 1 1))).re,
        Complex.ext (Complex.ofReal_re _).symm (by rw [him, Complex.ofReal_im])⟩
    have hb : C 1 1 * (starRingEnd ℂ) (C 1 1) = (Complex.normSq (C 1 1) : ℂ) := Complex.mul_conj (C 1 1)
    have hne : (Complex.normSq (C 1 1) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hX : u * C 0 1 + (starRingEnd ℂ) u * C 1 0 = ((ρ0 / Complex.normSq (C 1 1) : ℝ) : ℂ) * C 1 1 := by
      have h3 : (u * C 0 1 + (starRingEnd ℂ) u * C 1 0) * (Complex.normSq (C 1 1) : ℂ) = (ρ0 : ℂ) * C 1 1 := by
        rw [← hb]; linear_combination C 1 1 * hρ0
      push_cast
      rw [div_mul_eq_mul_div, eq_div_iff hne]
      exact h3
    generalize (ρ0 / Complex.normSq (C 1 1) : ℝ) = ρ at hX
    have hsq := Real.sq_sqrt (show 0 ≤ ρ ^ 2 + 4 * r by positivity)
    have ht : ((-ρ + Real.sqrt (ρ ^ 2 + 4 * r)) / 2) ^ 2 + ρ * ((-ρ + Real.sqrt (ρ ^ 2 + 4 * r)) / 2) - r = 0 := by
      linear_combination (1 / 4) * hsq
    generalize (-ρ + Real.sqrt (ρ ^ 2 + 4 * r)) / 2 = t at ht
    have hNpos : 0 < 1 + t ^ 2 := by positivity
    have hs := Real.mul_self_sqrt hNpos.le
    have hs0 : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    have hs2 : (Real.sqrt (1 + t ^ 2))⁻¹ * (Real.sqrt (1 + t ^ 2))⁻¹ * (1 + t ^ 2) = 1 := by
      nth_rewrite 3 [← hs]
      field_simp
    generalize (Real.sqrt (1 + t ^ 2))⁻¹ = s at hs2
    have hs2c : (s : ℂ) * s * (1 + (t : ℂ) ^ 2) = 1 := by exact_mod_cast hs2
    have htc : (t : ℂ) ^ 2 + (ρ : ℂ) * t - r = 0 := by exact_mod_cast ht
    refine gen (s : ℂ) ((s : ℂ) * (t : ℂ) * u) ?_ ?_
    · simp only [map_mul, Complex.conj_ofReal]
      linear_combination hs2c + (s : ℂ) ^ 2 * (t : ℂ) ^ 2 * hu
    · simp only [map_mul, Complex.conj_ofReal]
      rw [h]
      linear_combination (s : ℂ) ^ 2 * (t : ℂ) * hX + (s : ℂ) ^ 2 * (t : ℂ) ^ 2 * C 1 1 * hu + (s : ℂ) ^ 2 * C 1 1 * htc

theorem in1920b_perm (σ : Equiv.Perm (Fin 3)) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (Matrix.of fun (i : Fin 3) (k : Fin 3) => if i = σ k then (1 : ℂ) else 0).conjTranspose * M *
      (Matrix.of fun (i : Fin 3) (k : Fin 3) => if i = σ k then (1 : ℂ) else 0) = M.submatrix σ σ := by
  ext k l
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, apply_ite, Finset.sum_ite_eq']

theorem in1920b_rot_perm (σ : Equiv.Perm (Fin 3)) (C : Matrix (Fin 3) (Fin 3) ℂ) (r : ℝ) (hr : 0 ≤ r)
    (h : C (σ 0) (σ 0) = -(r : ℂ) * C (σ 1) (σ 1)) :
    ∃ V : Matrix (Fin 3) (Fin 3) ℂ, V.conjTranspose * V = 1 ∧
      (V.conjTranspose * C * V) 0 0 = 0 ∧ (V.conjTranspose * C * V) 2 2 = C (σ 2) (σ 2) ∧
      (V.conjTranspose * C * V).trace = C.trace := by
  obtain ⟨V, hV, h0, h2⟩ := in1920b_rot (C.submatrix σ σ) r hr (by simpa using h)
  have hP : (Matrix.of fun (i : Fin 3) (k : Fin 3) => if i = σ k then (1 : ℂ) else 0).conjTranspose *
      (Matrix.of fun (i : Fin 3) (k : Fin 3) => if i = σ k then (1 : ℂ) else 0) = 1 := by
    have := in1920b_perm σ 1
    rw [Matrix.mul_one] at this
    rw [this]; exact Matrix.submatrix_one_equiv σ
  have hPC := in1920b_perm σ C
  generalize (Matrix.of fun (i : Fin 3) (k : Fin 3) => if i = σ k then (1 : ℂ) else 0) = P at hP hPC
  have hcomp : (P * V).conjTranspose * C * (P * V) = V.conjTranspose * (C.submatrix σ σ) * V := by
    rw [Matrix.conjTranspose_mul, ← hPC]; simp only [Matrix.mul_assoc]
  have hUU : (P * V).conjTranspose * (P * V) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ P, hP, Matrix.one_mul, hV]
  refine ⟨P * V, hUU, ?_, ?_, ?_⟩
  · rw [hcomp]; exact h0
  · rw [hcomp, h2]; rfl
  · rw [Matrix.trace_mul_cycle, mul_eq_one_comm.mp hUU, Matrix.one_mul]

theorem in1920b_comp (C V U' : Matrix (Fin 3) (Fin 3) ℂ) (hV : V.conjTranspose * V = 1)
    (hU' : U'.conjTranspose * U' = 1)
    (h : ∀ a, (U'.conjTranspose * (V.conjTranspose * C * V) * U') a a = 0) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℂ, U.conjTranspose * U = 1 ∧ ∀ a, (U.conjTranspose * C * U) a a = 0 := by
  refine ⟨V * U', ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ V, hV, Matrix.one_mul, hU']
  · intro a
    have := h a
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using this

theorem in1920b_step3 (D : Matrix (Fin 3) (Fin 3) ℂ) (h0 : D 0 0 = 0) (h12 : D 1 1 = -D 2 2) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℂ, U.conjTranspose * U = 1 ∧ ∀ a, (U.conjTranspose * D * U) a a = 0 := by
  have a0 : (finRotate 3) 0 = 1 := by decide
  have a1 : (finRotate 3) 1 = 2 := by decide
  have a2 : (finRotate 3) 2 = 0 := by decide
  obtain ⟨V, hV, e0, e2, et⟩ := in1920b_rot_perm (finRotate 3) D 1 zero_le_one
    (by rw [a0, a1, h12]; push_cast; ring)
  rw [a2, h0] at e2
  rw [Matrix.trace_fin_three, Matrix.trace_fin_three, e0, e2, h0, h12] at et
  refine ⟨V, hV, fun a => ?_⟩
  fin_cases a
  · exact e0
  · show (V.conjTranspose * D * V) 1 1 = 0
    linear_combination et
  · exact e2

theorem in1920b_step2 (D : Matrix (Fin 3) (Fin 3) ℂ) (μ : ℂ) (h0 : D 0 0 = μ) (h1 : D 1 1 = μ)
    (h2 : D 2 2 = -2 * μ) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℂ, U.conjTranspose * U = 1 ∧ ∀ a, (U.conjTranspose * D * U) a a = 0 := by
  have a0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  have a1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
  have a2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
  obtain ⟨V, hV, e0, e2, et⟩ := in1920b_rot_perm (Equiv.swap 1 2) D (1 / 2) (by norm_num)
    (by rw [a0, a1, h0, h2]; push_cast; ring)
  rw [a2, h1] at e2
  rw [Matrix.trace_fin_three, Matrix.trace_fin_three, e0, e2, h0, h1, h2] at et
  obtain ⟨U', hU', hz⟩ := in1920b_step3 (V.conjTranspose * D * V) e0 (by rw [e2]; linear_combination et)
  exact in1920b_comp D V U' hV hU' hz

theorem traceless_three_by_three_unitarily_zero_diagonal (C : Matrix (Fin 3) (Fin 3) ℂ) (htr : C.trace = 0) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℂ, U.conjTranspose * U = 1 ∧ ∀ a, (U.conjTranspose * C * U) a a = 0 := by
  rw [Matrix.trace_fin_three] at htr
  obtain ⟨V, hV, e0, e2, -⟩ := in1920b_rot_perm 1 (C - ((C 0 0 + C 1 1) / 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) 1
    zero_le_one (by simp; ring)
  have hD : V.conjTranspose * (C - ((C 0 0 + C 1 1) / 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * V
      = V.conjTranspose * C * V - ((C 0 0 + C 1 1) / 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV]
  rw [hD] at e0 e2
  have et : (V.conjTranspose * C * V).trace = C.trace := by
    rw [Matrix.trace_mul_cycle, mul_eq_one_comm.mp hV, Matrix.one_mul]
  rw [Matrix.trace_fin_three, Matrix.trace_fin_three] at et
  simp at e0 e2
  have f0 : (V.conjTranspose * C * V) 0 0 = (C 0 0 + C 1 1) / 2 := by linear_combination e0
  have f2 : (V.conjTranspose * C * V) 2 2 = -2 * ((C 0 0 + C 1 1) / 2) := by linear_combination e2 + htr
  have f1 : (V.conjTranspose * C * V) 1 1 = (C 0 0 + C 1 1) / 2 := by linear_combination et + htr - f0 - f2
  obtain ⟨U', hU', hz⟩ := in1920b_step2 (V.conjTranspose * C * V) _ f0 f1 f2
  exact in1920b_comp C V U' hV hU' hz
