import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoCostRatio
import AFTD.Kb.GameTheoryEconomics.TwoCostWorstParamPoly
import AFTD.Kb.GameTheoryEconomics.TwoCostWorstCasePoly

/-!
# two_cost_ratio_minimized_at_cubic_root

Topic: mechanism_design   Node: 5452255c03e1

Provenance: formalization of a published result. Source: arXiv:2612.03036, Theorem 5

There exists a unique q₀ ∈ (0, 1) such that two_cost_worst_param_poly q₀ = 0, which satisfies two_cost_worst_case_poly (two_cost_ratio q₀) = 0 and minimizes two_cost_ratio q over all q ∈ (0, 1).
-/

lemma two_cost_ratio_minimized_at_cubic_root_poly_continuous :
    Continuous two_cost_worst_param_poly := by
  unfold two_cost_worst_param_poly
  continuity

lemma two_cost_ratio_minimized_at_cubic_root_exists_root :
    ∃ q₀ ∈ Set.Ioo (0 : ℝ) 1, two_cost_worst_param_poly q₀ = 0 := by
  have hcont : ContinuousOn two_cost_worst_param_poly (Set.Icc 0 1) :=
    two_cost_ratio_minimized_at_cubic_root_poly_continuous.continuousOn
  have h0 : two_cost_worst_param_poly 0 = -1 := by
    unfold two_cost_worst_param_poly; ring
  have h1 : two_cost_worst_param_poly 1 = 1 := by
    unfold two_cost_worst_param_poly; ring
  have hle : (0 : ℝ) ≤ 1 := by norm_num
  have hivt := intermediate_value_Ioo hle hcont
  rw [h0, h1] at hivt
  have hzero : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by simp
  rcases hivt hzero with ⟨q₀, hq₀, hfq₀⟩
  exact ⟨q₀, hq₀, hfq₀⟩

lemma two_cost_ratio_minimized_at_cubic_root_diff_pos (a b : ℝ) :
    0 < (a + (b - 1) / 2) ^ 2 + 3 / 4 * (b - 1 / 3) ^ 2 + 5 / 3 := by
  have h1 : 0 ≤ (a + (b - 1) / 2) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 3 / 4 * (b - 1 / 3) ^ 2 := by positivity
  linarith

lemma two_cost_ratio_minimized_at_cubic_root_injective :
    Function.Injective two_cost_worst_param_poly := by
  intro a b h
  have hid : two_cost_worst_param_poly b - two_cost_worst_param_poly a =
      (b - a) * ((a + (b - 1) / 2) ^ 2 + 3 / 4 * (b - 1 / 3) ^ 2 + 5 / 3) := by
    unfold two_cost_worst_param_poly; ring
  rw [h, sub_self] at hid
  have hpos := two_cost_ratio_minimized_at_cubic_root_diff_pos a b
  have : b - a = 0 := by
    cases mul_eq_zero.mp hid.symm with
    | inl hba => exact hba
    | inr hbad => linarith
  linarith

lemma two_cost_ratio_minimized_at_cubic_root_denom_pos {q : ℝ} (hq : 0 < q) :
    0 < 1 + q ^ 2 + 2 * q ^ 3 := by
  have h1 : 0 ≤ q ^ 2 := sq_nonneg q
  have h2 : 0 < 2 * q ^ 3 := by positivity
  linarith

lemma two_cost_ratio_minimized_at_cubic_root_worst_case_poly {q : ℝ} (hq : 0 < q)
    (hp : two_cost_worst_param_poly q = 0) :
    two_cost_worst_case_poly (two_cost_ratio q) = 0 := by
  have hd_pos := two_cost_ratio_minimized_at_cubic_root_denom_pos hq
  have hid : 7 * (1 + 2 * q ^ 3 + q ^ 4) ^ 3 -
    18 * (1 + 2 * q ^ 3 + q ^ 4) ^ 2 * (1 + q ^ 2 + 2 * q ^ 3) +
    23 * (1 + 2 * q ^ 3 + q ^ 4) * (1 + q ^ 2 + 2 * q ^ 3) ^ 2 -
    11 * (1 + q ^ 2 + 2 * q ^ 3) ^ 3 =
    two_cost_worst_param_poly q *
    (7 * q ^ 9 + 13 * q ^ 8 + 13 * q ^ 7 + 22 * q ^ 6 + 15 * q ^ 5 - 4 * q ^ 4 - q ^ 3 + 2 * q ^ 2 - 2 * q - 1) := by
    unfold two_cost_worst_param_poly; ring
  rw [hp, zero_mul] at hid
  unfold two_cost_worst_case_poly two_cost_ratio
  have hdiv : 7 * ((1 + 2 * q ^ 3 + q ^ 4) / (1 + q ^ 2 + 2 * q ^ 3)) ^ 3 -
    18 * ((1 + 2 * q ^ 3 + q ^ 4) / (1 + q ^ 2 + 2 * q ^ 3)) ^ 2 +
    23 * ((1 + 2 * q ^ 3 + q ^ 4) / (1 + q ^ 2 + 2 * q ^ 3)) - 11 =
    (7 * (1 + 2 * q ^ 3 + q ^ 4) ^ 3 -
      18 * (1 + 2 * q ^ 3 + q ^ 4) ^ 2 * (1 + q ^ 2 + 2 * q ^ 3) +
      23 * (1 + 2 * q ^ 3 + q ^ 4) * (1 + q ^ 2 + 2 * q ^ 3) ^ 2 -
      11 * (1 + q ^ 2 + 2 * q ^ 3) ^ 3) / (1 + q ^ 2 + 2 * q ^ 3) ^ 3 := by
    field_simp
  rw [hdiv, hid, zero_div]

lemma two_cost_ratio_minimized_at_cubic_root_quad_factor_nonneg (q q0 : ℝ) (hq : 0 < q)
    (hq0_pos : 0 < q0) (hq0_lt : q0 < 1) :
    0 ≤ (3 * (q0 - 2 / 3) ^ 2 + 5 / 3) * q ^ 2 + (2 * (q0 - 1) ^ 2 + 2) * q + (1 - q0 ^ 2) := by
  have hA : 0 ≤ 3 * (q0 - 2 / 3) ^ 2 + 5 / 3 := by positivity
  have hB : 0 ≤ 2 * (q0 - 1) ^ 2 + 2 := by positivity
  have hC : 0 ≤ 1 - q0 ^ 2 := by
    have : q0 ^ 2 ≤ 1 := by
      calc q0 ^ 2 ≤ q0 * 1 := by nlinarith
      _ ≤ 1 := by linarith
    linarith
  have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
  have hq_pos : 0 ≤ q := le_of_lt hq
  positivity

theorem two_cost_ratio_minimized_at_cubic_root_ratio_diff_identity (q q0 : ℝ) :
  (1 + 2 * q ^ 3 + q ^ 4) * (3 * q0 ^ 2 - 4 * q0 + 3) -
  (q0 ^ 2 - 5 * q0 + 4) * (1 + q ^ 2 + 2 * q ^ 3) =
  (q - q0) ^ 2 * (
    (3 * q0 ^ 2 - 4 * q0 + 3) * q ^ 2 +
    (6 * q0 ^ 3 - 4 * q0 ^ 2 + 8 * q0 - 2) * q +
    (9 * q0 ^ 4 - 4 * q0 ^ 3 + 12 * q0 ^ 2 + q0 - 4)
  ) +
  (q0 ^ 3 - q0 ^ 2 + 2 * q0 - 1) * (
    (12 * q0 ^ 2 + 8 * q0) * q - 9 * q0 ^ 3 - 5 * q0 ^ 2 + q0 + 1
  ) := by
  ring

lemma two_cost_ratio_minimized_at_cubic_root_min (q q0 : ℝ) (hq : q ∈ Set.Ioo 0 1)
    (hq0 : q0 ∈ Set.Ioo 0 1) (hp0 : two_cost_worst_param_poly q0 = 0) :
    two_cost_ratio q0 ≤ two_cost_ratio q := by
  have hq_pos : 0 < q := hq.1
  have hq0_pos : 0 < q0 := hq0.1
  have hq0_lt : q0 < 1 := hq0.2
  have hd_q : 0 < 1 + q ^ 2 + 2 * q ^ 3 := two_cost_ratio_minimized_at_cubic_root_denom_pos hq_pos
  have hd_q0 : 0 < 1 + q0 ^ 2 + 2 * q0 ^ 3 := two_cost_ratio_minimized_at_cubic_root_denom_pos hq0_pos
  have hD0_eq : 1 + q0 ^ 2 + 2 * q0 ^ 3 = 3 * q0 ^ 2 - 4 * q0 + 3 := by
    have hid : 1 + q0 ^ 2 + 2 * q0 ^ 3 =
      2 * two_cost_worst_param_poly q0 + (3 * q0 ^ 2 - 4 * q0 + 3) := by
      unfold two_cost_worst_param_poly; ring
    rw [hp0] at hid; linarith
  have hN0_eq : 1 + 2 * q0 ^ 3 + q0 ^ 4 = q0 ^ 2 - 5 * q0 + 4 := by
    have hid : 1 + 2 * q0 ^ 3 + q0 ^ 4 =
      (q0 + 3) * two_cost_worst_param_poly q0 + (q0 ^ 2 - 5 * q0 + 4) := by
      unfold two_cost_worst_param_poly; ring
    rw [hp0] at hid; linarith
  have hquad : (3 * q0 ^ 2 - 4 * q0 + 3) * q ^ 2 +
    (6 * q0 ^ 3 - 4 * q0 ^ 2 + 8 * q0 - 2) * q +
    (9 * q0 ^ 4 - 4 * q0 ^ 3 + 12 * q0 ^ 2 + q0 - 4) =
    (3 * (q0 - 2 / 3) ^ 2 + 5 / 3) * q ^ 2 + (2 * (q0 - 1) ^ 2 + 2) * q + (1 - q0 ^ 2) := by
    have h1 : 3 * q0 ^ 2 - 4 * q0 + 3 = 3 * (q0 - 2 / 3) ^ 2 + 5 / 3 := by ring
    have h2 : 6 * q0 ^ 3 - 4 * q0 ^ 2 + 8 * q0 - 2 =
      6 * two_cost_worst_param_poly q0 + 2 * (q0 - 1) ^ 2 + 2 := by
      unfold two_cost_worst_param_poly; ring
    have h3 : 9 * q0 ^ 4 - 4 * q0 ^ 3 + 12 * q0 ^ 2 + q0 - 4 =
      (9 * q0 + 5) * two_cost_worst_param_poly q0 + (1 - q0 ^ 2) := by
      unfold two_cost_worst_param_poly; ring
    rw [hp0, mul_zero, zero_add] at h2
    rw [hp0, mul_zero, zero_add] at h3
    rw [h1, h2, h3]
  have hdiff_num : (1 + 2 * q ^ 3 + q ^ 4) * (1 + q0 ^ 2 + 2 * q0 ^ 3) -
    (1 + 2 * q0 ^ 3 + q0 ^ 4) * (1 + q ^ 2 + 2 * q ^ 3) =
    (q - q0) ^ 2 * ((3 * (q0 - 2 / 3) ^ 2 + 5 / 3) * q ^ 2 + (2 * (q0 - 1) ^ 2 + 2) * q + (1 - q0 ^ 2)) := by
    rw [hD0_eq, hN0_eq]
    have hid := two_cost_ratio_minimized_at_cubic_root_ratio_diff_identity q q0
    have hp0' : q0 ^ 3 - q0 ^ 2 + 2 * q0 - 1 = 0 := hp0
    rw [hp0', zero_mul, add_zero] at hid
    rw [hid, hquad]
  have hdiff_ge : 0 ≤ (1 + 2 * q ^ 3 + q ^ 4) * (1 + q0 ^ 2 + 2 * q0 ^ 3) -
    (1 + 2 * q0 ^ 3 + q0 ^ 4) * (1 + q ^ 2 + 2 * q ^ 3) := by
    rw [hdiff_num]
    have hsq : 0 ≤ (q - q0) ^ 2 := sq_nonneg _
    have hqf := two_cost_ratio_minimized_at_cubic_root_quad_factor_nonneg q q0 hq_pos hq0_pos hq0_lt
    positivity
  unfold two_cost_ratio
  have hsub : (1 + 2 * q ^ 3 + q ^ 4) / (1 + q ^ 2 + 2 * q ^ 3) -
    (1 + 2 * q0 ^ 3 + q0 ^ 4) / (1 + q0 ^ 2 + 2 * q0 ^ 3) =
    ((1 + 2 * q ^ 3 + q ^ 4) * (1 + q0 ^ 2 + 2 * q0 ^ 3) -
    (1 + 2 * q0 ^ 3 + q0 ^ 4) * (1 + q ^ 2 + 2 * q ^ 3)) /
    ((1 + q ^ 2 + 2 * q ^ 3) * (1 + q0 ^ 2 + 2 * q0 ^ 3)) := by
    have : 1 + q ^ 2 + 2 * q ^ 3 ≠ 0 := ne_of_gt hd_q
    have : 1 + q0 ^ 2 + 2 * q0 ^ 3 ≠ 0 := ne_of_gt hd_q0
    field_simp
  rw [← sub_nonneg]
  rw [hsub]
  have hdenom : 0 < (1 + q ^ 2 + 2 * q ^ 3) * (1 + q0 ^ 2 + 2 * q0 ^ 3) := mul_pos hd_q hd_q0
  exact div_nonneg hdiff_ge (le_of_lt hdenom)

/-- The welfare ratio R(q) on (0, 1) is minimized at the unique root of q³ - q² + 2q - 1 = 0, which satisfies 7x³ - 18x² + 23x - 11 = 0. -/
theorem two_cost_ratio_minimized_at_cubic_root : ∃ q₀ ∈ Set.Ioo (0 : ℝ) 1, two_cost_worst_param_poly q₀ = 0 ∧ two_cost_worst_case_poly (two_cost_ratio q₀) = 0 ∧ (∀ q ∈ Set.Ioo (0 : ℝ) 1, two_cost_ratio q₀ ≤ two_cost_ratio q) ∧ (∀ q' ∈ Set.Ioo (0 : ℝ) 1, two_cost_worst_param_poly q' = 0 → q' = q₀) := by
  obtain ⟨q₀, hq₀, hp0⟩ := two_cost_ratio_minimized_at_cubic_root_exists_root
  refine ⟨q₀, hq₀, hp0, ?_, ?_, ?_⟩
  · exact two_cost_ratio_minimized_at_cubic_root_worst_case_poly hq₀.1 hp0
  · intro q hq
    exact two_cost_ratio_minimized_at_cubic_root_min q q₀ hq hq₀ hp0
  · intro q' hq' hp'
    have heq : two_cost_worst_param_poly q' = two_cost_worst_param_poly q₀ := by
      rw [hp', hp0]
    exact two_cost_ratio_minimized_at_cubic_root_injective heq
