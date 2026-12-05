import AFTD.Prelude
import AFTD.Kb.Tcs.ContentionGaussianMomentGamma
import AFTD.Kb.Tcs.EvenNormalQuadraturePositivePart

/-!
# even_normal_quadrature_positive_part_two

Topic: online_algorithms   Node: d4a805fa8a23

Provenance: formalization of a published result. Source: arXiv:2612.01408, OP-3052

The order-4 standard normal quadrature positive-part coefficient even_normal_quadrature_positive_part 2 equals the seven-wise contention constant gamma.
-/

/-- The four-node positive-part standard normal quadrature coefficient equals γ. -/
theorem even_normal_quadrature_positive_part_two : even_normal_quadrature_positive_part 2 = contention_gaussian_moment_gamma := by
  classical
  let a : ℝ := Real.sqrt (3 - Real.sqrt 6)
  let b : ℝ := Real.sqrt (3 + Real.sqrt 6)
  let H : Polynomial ℝ := (Polynomial.hermite 4).map (Int.castRingHom ℝ)
  have h6 : (Real.sqrt 6)^2 = 6 := Real.sq_sqrt (by norm_num)
  have h6lt : Real.sqrt 6 < 3 := by
    rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 3)]
    norm_num
  have ha2 : a^2 = 3 - Real.sqrt 6 := by
    simp only [a]
    exact Real.sq_sqrt (by linarith)
  have hb2 : b^2 = 3 + Real.sqrt 6 := by
    simp only [b]
    exact Real.sq_sqrt (by linarith [Real.sqrt_nonneg 6])
  have hapos : 0 < a := by
    simp only [a]
    exact Real.sqrt_pos.2 (by linarith)
  have hbpos : 0 < b := by
    simp only [b]
    exact Real.sqrt_pos.2 (by linarith [Real.sqrt_nonneg 6])
  have hane : a ≠ 0 := ne_of_gt hapos
  have hbne : b ≠ 0 := ne_of_gt hbpos
  have hab : a ≠ b := by
    intro h
    have : a^2 = b^2 := by rw [h]
    rw [ha2, hb2] at this
    nlinarith [h6]
  have hHpoly : H = (Polynomial.X:Polynomial ℝ)^4 - 6*Polynomial.X^2 + 3 := by
    simp only [H]
    simp only [Polynomial.hermite_succ, Polynomial.hermite_zero]
    simp
    ring
  have hfac_eq : (Polynomial.X - Polynomial.C a)*(Polynomial.X + Polynomial.C a)*(Polynomial.X - Polynomial.C b)*(Polynomial.X + Polynomial.C b)
      = (Polynomial.X:Polynomial ℝ)^4 - 6*Polynomial.X^2 + 3 := by
    have hprod : a^2 * b^2 = 3 := by nlinarith
    have hsum : a^2 + b^2 = 6 := by linarith
    have h1 : (Polynomial.X - Polynomial.C a)*(Polynomial.X + Polynomial.C a) = Polynomial.X^2 - Polynomial.C (a^2) := by
      rw [show (Polynomial.X - Polynomial.C a)*(Polynomial.X + Polynomial.C a)
        = Polynomial.X^2 - Polynomial.C a * Polynomial.C a by ring]
      rw [← Polynomial.C_mul]
      rw [show a * a = a ^ 2 from (pow_two a).symm]
    have h2 : (Polynomial.X - Polynomial.C b)*(Polynomial.X + Polynomial.C b) = Polynomial.X^2 - Polynomial.C (b^2) := by
      rw [show (Polynomial.X - Polynomial.C b)*(Polynomial.X + Polynomial.C b)
        = Polynomial.X^2 - Polynomial.C b * Polynomial.C b by ring]
      rw [← Polynomial.C_mul]
      rw [show b * b = b ^ 2 from (pow_two b).symm]
    calc (Polynomial.X - Polynomial.C a)*(Polynomial.X + Polynomial.C a)*(Polynomial.X - Polynomial.C b)*(Polynomial.X + Polynomial.C b)
        = ((Polynomial.X - Polynomial.C a)*(Polynomial.X + Polynomial.C a)) * ((Polynomial.X - Polynomial.C b)*(Polynomial.X + Polynomial.C b)) := by ring
      _ = (Polynomial.X^2 - Polynomial.C (a^2)) * (Polynomial.X^2 - Polynomial.C (b^2)) := by rw [h1, h2]
      _ = Polynomial.X^4 - Polynomial.C (a^2 + b^2) * Polynomial.X^2 + Polynomial.C (a^2 * b^2) := by
          rw [show (Polynomial.X^2 - Polynomial.C (a^2)) * (Polynomial.X^2 - Polynomial.C (b^2))
            = Polynomial.X^4 - (Polynomial.C (a^2) + Polynomial.C (b^2)) * Polynomial.X^2 + Polynomial.C (a^2) * Polynomial.C (b^2) by ring]
          rw [← Polynomial.C_add, ← Polynomial.C_mul]
      _ = Polynomial.X^4 - 6*Polynomial.X^2 + 3 := by
          rw [hsum, hprod]
          have hC6 : (Polynomial.C (6:ℝ) : Polynomial ℝ) = 6 := map_natCast Polynomial.C 6
          have hC3 : (Polynomial.C (3:ℝ) : Polynomial ℝ) = 3 := map_natCast Polynomial.C 3
          rw [hC6, hC3]
  have hHfac : H = (Polynomial.X - Polynomial.C a)*(Polynomial.X + Polynomial.C a)*(Polynomial.X - Polynomial.C b)*(Polynomial.X + Polynomial.C b) :=
    hHpoly.trans hfac_eq.symm
  have hn : H ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval (0:ℝ)) h
    rw [hHpoly] at he
    simp at he
  have hr : H.roots.toFinset.filter (fun z => 0<z) = {a,b} := by
    ext z
    rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hn, Finset.mem_insert, Finset.mem_singleton]
    simp only [Polynomial.IsRoot, hHfac, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    constructor
    · rintro ⟨hroot, hz⟩
      rcases mul_eq_zero.1 hroot with h1 | h1
      · rcases mul_eq_zero.1 h1 with h2 | h2
        · rcases mul_eq_zero.1 h2 with h3 | h3
          · left; linarith
          · exfalso; linarith
        · right; linarith
      · exfalso; linarith
    · rintro (rfl | rfl)
      · exact ⟨by simp, hapos⟩
      · exact ⟨by simp, hbpos⟩
  change (∑ z ∈ H.roots.toFinset.filter (fun z => 0<z), ((4:ℕ).factorial : ℝ) * z / (Polynomial.eval z (Polynomial.derivative H))^2) = contention_gaussian_moment_gamma
  rw [hr]
  rw [Finset.sum_insert (by simp [hab]), Finset.sum_singleton]
  have hderiv : Polynomial.derivative H = 4*(Polynomial.X:Polynomial ℝ)^3 - 12*Polynomial.X := by
    rw [hHpoly]
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_ofNat]
    rw [Polynomial.C_eq_natCast, Polynomial.C_eq_natCast]
    norm_num
    ring
  have ht1 : ((4:ℕ).factorial : ℝ) * a / (Polynomial.eval a (Polynomial.derivative H))^2 = 1/(4*a) := by
    rw [hderiv]
    have hd : Polynomial.eval a (4*(Polynomial.X:Polynomial ℝ)^3 - 12*Polynomial.X) = -4*a*Real.sqrt 6 := by
      simp
      rw [show a^3 = a*a^2 by ring, ha2]
      ring
    have hsq : (Polynomial.eval a (4*(Polynomial.X:Polynomial ℝ)^3 - 12*Polynomial.X))^2 = 96*a^2 := by
      rw [hd, show (-4*a*Real.sqrt 6)^2 = 16*a^2*(Real.sqrt 6)^2 by ring, h6]
      ring
    rw [show ((4:ℕ).factorial : ℝ) = 24 by norm_num, hsq]
    field_simp
    ring
  have ht2 : ((4:ℕ).factorial : ℝ) * b / (Polynomial.eval b (Polynomial.derivative H))^2 = 1/(4*b) := by
    rw [hderiv]
    have hd : Polynomial.eval b (4*(Polynomial.X:Polynomial ℝ)^3 - 12*Polynomial.X) = 4*b*Real.sqrt 6 := by
      simp
      rw [show b^3 = b*b^2 by ring, hb2]
      ring
    have hsq : (Polynomial.eval b (4*(Polynomial.X:Polynomial ℝ)^3 - 12*Polynomial.X))^2 = 96*b^2 := by
      rw [hd, show (4*b*Real.sqrt 6)^2 = 16*b^2*(Real.sqrt 6)^2 by ring, h6]
      ring
    rw [show ((4:ℕ).factorial : ℝ) = 24 by norm_num, hsq]
    field_simp
    ring
  rw [ht1, ht2]
  rw [contention_gaussian_moment_gamma]
  change 1/(4*a) + 1/(4*b) = ((3+Real.sqrt 6)*a + (3-Real.sqrt 6)*b)/12
  have hainv : 1/a = a*(3+Real.sqrt 6)/3 := by
    field_simp
    nlinarith
  have hbinv : 1/b = b*(3-Real.sqrt 6)/3 := by
    field_simp
    nlinarith
  calc 1/(4*a) + 1/(4*b) = (1/4)*(1/a) + (1/4)*(1/b) := by ring
    _ = (1/4)*(a*(3+Real.sqrt 6)/3) + (1/4)*(b*(3-Real.sqrt 6)/3) := by rw [hainv, hbinv]
    _ = ((3+Real.sqrt 6)*a + (3-Real.sqrt 6)*b)/12 := by ring
