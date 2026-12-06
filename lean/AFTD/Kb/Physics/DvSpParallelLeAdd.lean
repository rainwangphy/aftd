import AFTD.Prelude
import AFTD.Kb.Physics.DvSpParallel
import AFTD.Kb.Physics.DvSpLargeSchmidt

/-!
# dv_sp_parallel_le_add

Topic: quantum_mechanics   Node: 40bf5cb53f7b

Provenance: helper lemma.

For unit-interval concurrence inputs, the binary parallel output is at most the sum of the inputs.
-/

private lemma dv_sp_parallel_le_add_bounds (c : ℝ) (_hc : c ∈ Set.Icc 0 1) :
    (1/2 : ℝ) ≤ dv_sp_large_schmidt c ∧ dv_sp_large_schmidt c ≤ 1 := by
  constructor
  · unfold dv_sp_large_schmidt
    have := Real.sqrt_nonneg (1 - c^2)
    linarith
  · unfold dv_sp_large_schmidt
    have h1 : Real.sqrt (1 - c^2) ≤ 1 := by
      rw [Real.sqrt_le_one]
      nlinarith
    linarith

private lemma dv_sp_parallel_le_add_sq_id (c : ℝ) (hc : c ∈ Set.Icc 0 1) :
    c^2 = 4 * dv_sp_large_schmidt c * (1 - dv_sp_large_schmidt c) := by
  unfold dv_sp_large_schmidt
  have h : Real.sqrt (1 - c^2)^2 = 1 - c^2 := Real.sq_sqrt (by nlinarith [hc.1, hc.2])
  nlinarith [h]

private lemma dv_sp_parallel_le_add_ge (c : ℝ) (hc : c ∈ Set.Icc 0 1) :
    2 * (1 - dv_sp_large_schmidt c) ≤ c := by
  obtain ⟨hlo, hhi⟩ := dv_sp_parallel_le_add_bounds c hc
  have hsq := dv_sp_parallel_le_add_sq_id c hc
  refine le_of_sq_le_sq ?_ hc.1
  nlinarith [hsq, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - dv_sp_large_schmidt c) (by linarith : (0:ℝ) ≤ 2*dv_sp_large_schmidt c - 1)]

theorem dv_sp_parallel_le_add (a b : ℝ) (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) : dv_sp_parallel a b ≤ a+b := by
  obtain ⟨hxlo, hxhi⟩ := dv_sp_parallel_le_add_bounds a ha
  obtain ⟨hylo, hyhi⟩ := dv_sp_parallel_le_add_bounds b hb
  have hxa := dv_sp_parallel_le_add_sq_id a ha
  have hya := dv_sp_parallel_le_add_sq_id b hb
  have hage := dv_sp_parallel_le_add_ge a ha
  have hbge := dv_sp_parallel_le_add_ge b hb
  have hab : 0 ≤ a + b := by linarith [ha.1, hb.1]
  rcases le_total (dv_sp_large_schmidt a * dv_sp_large_schmidt b) (1/2) with hle | hge
  · have hmax : max (1/2:ℝ) (dv_sp_large_schmidt a * dv_sp_large_schmidt b) = 1/2 := max_eq_left hle
    have hout : dv_sp_parallel a b = 1 := by
      unfold dv_sp_parallel
      rw [hmax]
      dsimp only
      rw [show Real.sqrt ((1/2:ℝ) * (1 - 1/2)) = 1/2 by
        rw [show (1/2:ℝ)*(1-1/2) = (1/2)*(1/2) by norm_num, Real.sqrt_mul_self (by norm_num)]]
      norm_num
    rw [hout]
    have key : dv_sp_large_schmidt a + dv_sp_large_schmidt b ≤ 3/2 := by
      nlinarith [hle, mul_nonneg (by linarith : (0:ℝ) ≤ dv_sp_large_schmidt a - 1/2) (by linarith : (0:ℝ) ≤ dv_sp_large_schmidt b - 1/2)]
    linarith [hage, hbge, key]
  · have hmax : max (1/2:ℝ) (dv_sp_large_schmidt a * dv_sp_large_schmidt b) = dv_sp_large_schmidt a * dv_sp_large_schmidt b := max_eq_right hge
    refine le_of_sq_le_sq ?_ hab
    unfold dv_sp_parallel
    rw [hmax]
    dsimp only
    have harg : 0 ≤ dv_sp_large_schmidt a * dv_sp_large_schmidt b * (1 - dv_sp_large_schmidt a * dv_sp_large_schmidt b) := by
      have hle1 : dv_sp_large_schmidt a * dv_sp_large_schmidt b ≤ 1 := by nlinarith [hxhi, hyhi]
      nlinarith [hle1, mul_nonneg (by linarith : (0:ℝ) ≤ dv_sp_large_schmidt a) (by linarith : (0:ℝ) ≤ dv_sp_large_schmidt b)]
    have hsq : (2 * Real.sqrt (dv_sp_large_schmidt a * dv_sp_large_schmidt b * (1 - dv_sp_large_schmidt a * dv_sp_large_schmidt b)))^2
        = 4*(dv_sp_large_schmidt a * dv_sp_large_schmidt b * (1 - dv_sp_large_schmidt a * dv_sp_large_schmidt b)) := by
      rw [mul_pow, Real.sq_sqrt harg]; ring
    rw [hsq]
    have hnonneg : 0 ≤ (1 - dv_sp_large_schmidt a)*(1 - dv_sp_large_schmidt b)*(dv_sp_large_schmidt a + dv_sp_large_schmidt b + dv_sp_large_schmidt a*dv_sp_large_schmidt b) := by
      apply mul_nonneg
      · apply mul_nonneg <;> linarith
      · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ dv_sp_large_schmidt a) (by linarith : (0:ℝ) ≤ dv_sp_large_schmidt b)]
    have hab_sq : (a+b)^2 = a^2 + b^2 + 2*(a*b) := by ring
    have hab_nonneg : 0 ≤ a*b := mul_nonneg ha.1 hb.1
    nlinarith [hxa, hya, hnonneg, hab_sq, hab_nonneg]
