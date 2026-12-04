import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoCostSeller
import AFTD.Kb.GameTheoryEconomics.TwoCostRatio
import AFTD.Kb.GameTheoryEconomics.TwoCostWorstCasePoly

/-!
# two_cost_seller_class_guarantee

Topic: mechanism_design   Node: 5132f65a6e56

Provenance: formalization of a published result. Source: arXiv:2612.03036, Theorem 5

There exists ρ₂ ∈ (0, 1) such that two_cost_worst_case_poly ρ₂ = 0, ρ₂ ≤ two_cost_ratio (√(1 - S.a)) for all two-cost sellers S, and for every ε > 0 there exists a two-cost seller S with two_cost_ratio (√(1 - S.a)) < ρ₂ + ε.
-/

private lemma two_cost_seller_class_guarantee_key (q : ℝ) (hq : 0 < q) :
    two_cost_worst_case_poly (two_cost_ratio q) * (2 * q ^ 2 - q + 1) ^ 3
      = (q ^ 3 - q ^ 2 + 2 * q - 1) ^ 2 * (7 * q ^ 3 - q ^ 2 + q + 1) := by
  unfold two_cost_worst_case_poly two_cost_ratio
  have h1 : 1 + q ^ 2 + 2 * q ^ 3 ≠ 0 := by nlinarith [sq_nonneg q, pow_pos hq 3]
  have h2 : 2 * q ^ 2 - q + 1 ≠ 0 := by nlinarith [sq_nonneg (q - 1/4)]
  field_simp
  ring

private lemma two_cost_seller_class_guarantee_den_pos (q : ℝ) : 0 < 2 * q ^ 2 - q + 1 := by
  nlinarith [sq_nonneg (q - 1/4)]

private lemma two_cost_seller_class_guarantee_strictMono : StrictMono two_cost_worst_case_poly := by
  intro x y hxy
  unfold two_cost_worst_case_poly
  have hfac : 7*y^3 - 18*y^2 + 23*y - 11 - (7*x^3 - 18*x^2 + 23*x - 11)
      = (y - x) * (7*(y^2 + x*y + x^2) - 18*(x+y) + 23) := by ring
  have hq : 0 < 7*(y^2 + x*y + x^2) - 18*(x+y) + 23 := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (2*x + 2*y - 24/7)]
  nlinarith

private lemma two_cost_seller_class_guarantee_nonneg (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ two_cost_worst_case_poly (two_cost_ratio q) := by
  have hkey := two_cost_seller_class_guarantee_key q hq0
  have hd : 0 < (2 * q ^ 2 - q + 1) ^ 3 := by
    have := two_cost_seller_class_guarantee_den_pos q
    positivity
  have hfac : 0 ≤ 7 * q ^ 3 - q ^ 2 + q + 1 := by
    nlinarith [hq0, hq1, mul_pos hq0 (by linarith : (0:ℝ) < 1 - q)]
  have hrhs : 0 ≤ (q ^ 3 - q ^ 2 + 2 * q - 1) ^ 2 * (7 * q ^ 3 - q ^ 2 + q + 1) :=
    mul_nonneg (sq_nonneg _) hfac
  have h : 0 ≤ (2 * q ^ 2 - q + 1) ^ 3 * two_cost_worst_case_poly (two_cost_ratio q) := by
    rw [mul_comm, hkey]; exact hrhs
  exact nonneg_of_mul_nonneg_right h hd

/-- The welfare guarantee on the class of two-cost sellers is the real root of 7x³ - 18x² + 23x - 11 = 0. -/
theorem two_cost_seller_class_guarantee : ∃ ρ₂ ∈ Set.Ioo (0 : ℝ) 1, two_cost_worst_case_poly ρ₂ = 0 ∧ (∀ S : TwoCostSeller, ρ₂ ≤ two_cost_ratio (Real.sqrt (1 - S.a))) ∧ (∀ ε > 0, ∃ S : TwoCostSeller, two_cost_ratio (Real.sqrt (1 - S.a)) < ρ₂ + ε) := by
  have hroot : ∃ q ∈ Set.Ioo (0 : ℝ) 1, q ^ 3 - q ^ 2 + 2 * q - 1 = 0 := by
    have hcont : ContinuousOn (fun x : ℝ => x^3 - x^2 + 2*x - 1) (Set.Icc 0 1) := by fun_prop
    have hsub := intermediate_value_Ioo (a := (0:ℝ)) (b := 1) (by norm_num) hcont
    have h0 : (0:ℝ) ∈ Set.Ioo ((0:ℝ)^3 - 0^2 + 2*0 - 1) ((1:ℝ)^3 - 1^2 + 2*1 - 1) := by
      norm_num
    obtain ⟨q, hq, hqeq⟩ := hsub h0
    exact ⟨q, hq, hqeq⟩
  obtain ⟨q₀, hq₀mem, hq₀root⟩ := hroot
  have hq₀0 : 0 < q₀ := hq₀mem.1
  have hq₀1 : q₀ < 1 := hq₀mem.2
  have hP0 : two_cost_worst_case_poly (two_cost_ratio q₀) = 0 := by
    have hkey := two_cost_seller_class_guarantee_key q₀ hq₀0
    have hd : 0 < (2 * q₀ ^ 2 - q₀ + 1) ^ 3 := by
      have := two_cost_seller_class_guarantee_den_pos q₀
      positivity
    rw [hq₀root] at hkey
    simp only [zero_pow (by norm_num : (2:ℕ) ≠ 0), zero_mul] at hkey
    rcases mul_eq_zero.mp hkey with h | h
    · exact h
    · exact absurd h hd.ne'
  refine ⟨two_cost_ratio q₀, ?_, hP0, ?_, ?_⟩
  · constructor
    · unfold two_cost_ratio
      apply div_pos <;> nlinarith [hq₀0, pow_pos hq₀0 2, pow_pos hq₀0 3]
    · unfold two_cost_ratio
      rw [div_lt_one (by nlinarith [sq_nonneg q₀, pow_pos hq₀0 2, pow_pos hq₀0 3])]
      nlinarith [hq₀0, hq₀1, mul_pos hq₀0 hq₀0]
  · intro S
    have hq0 : 0 < Real.sqrt (1 - S.a) := by
      apply Real.sqrt_pos.mpr
      linarith [S.ha1]
    have hq1 : Real.sqrt (1 - S.a) < 1 := by
      rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)]
      linarith [S.ha0]
    have hnn := two_cost_seller_class_guarantee_nonneg (Real.sqrt (1 - S.a)) hq0 hq1
    exact (two_cost_seller_class_guarantee_strictMono.le_iff_le).mp (by rw [hP0]; exact hnn)
  · intro ε hε
    refine ⟨⟨0, 1, 1 - q₀ ^ 2, by norm_num, le_refl 0, ?_, ?_⟩, ?_⟩
    · nlinarith [hq₀0, hq₀1, mul_pos hq₀0 hq₀0]
    · nlinarith [hq₀0, hq₀1, mul_pos hq₀0 hq₀0]
    · have hsq : Real.sqrt (1 - (1 - q₀ ^ 2)) = q₀ := by
        rw [show (1:ℝ) - (1 - q₀ ^ 2) = q₀ ^ 2 by ring, Real.sqrt_sq (le_of_lt hq₀0)]
      rw [hsq]
      linarith
