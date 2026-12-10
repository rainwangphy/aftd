import AFTD.Prelude
import AFTD.Kb.Tcs.TsallisOrderHalfB
import AFTD.Kb.Tcs.NoiseOperator

/-!
# order_half_tsallis_mutual_information_n_one

Topic: information   Node: 815ada621ba9

Provenance: helper lemma. arXiv:2612.11578 Conjecture 3.11 (dimension n = 1)

For dimension n = 1, every real correlation ρ with 0 < |ρ| and |ρ| < 9/10, and every function g : (Fin 1 → Bool) → ℝ satisfying ∀ x, g x = 0 ∨ g x = 1, the order-1/2 Tsallis mutual information inequality holds: tsallis_order_half_b ((1 / (2 : ℝ) ^ 1) * ∑ x, g x) - (1 / (2 : ℝ) ^ 1) * ∑ x, tsallis_order_half_b (noise_operator 1 ρ g x) ≤ tsallis_order_half_b (1 / 2) - tsallis_order_half_b ((1 - |ρ|) / 2).
-/

open scoped BigOperators

private def order_half_tsallis_mutual_information_n_one_Z0 : Fin 1 → Bool := fun _ => false
private def order_half_tsallis_mutual_information_n_one_Z1 : Fin 1 → Bool := fun _ => true

private lemma order_half_tsallis_mutual_information_n_one_b_zero :
    tsallis_order_half_b 0 = 0 := by
  unfold tsallis_order_half_b; norm_num

private lemma order_half_tsallis_mutual_information_n_one_b_one :
    tsallis_order_half_b 1 = 0 := by
  unfold tsallis_order_half_b; norm_num

private lemma order_half_tsallis_mutual_information_n_one_b_symm (p : ℝ) :
    tsallis_order_half_b p = tsallis_order_half_b (1 - p) := by
  unfold tsallis_order_half_b
  rw [show (1:ℝ) - (1 - p) = p by ring]
  ring

private lemma order_half_tsallis_mutual_information_n_one_b_le_half (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    tsallis_order_half_b p ≤ tsallis_order_half_b (1 / 2) := by
  unfold tsallis_order_half_b
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num]
  have h1p : 0 ≤ 1 - p := by linarith
  have hsq_p : √p * √p = p := Real.mul_self_sqrt hp0
  have hsq_1p : √(1 - p) * √(1 - p) = 1 - p := Real.mul_self_sqrt h1p
  have hsq_half : (√((1:ℝ)/2))^2 = (1:ℝ)/2 := Real.sq_sqrt (by norm_num)
  have hbound : √p + √(1 - p) ≤ 2 * √((1:ℝ)/2) := by
    apply le_of_sq_le_sq _ (by positivity)
    have h2 : (2 * √((1:ℝ)/2))^2 = 2 := by rw [mul_pow, hsq_half]; norm_num
    rw [h2]
    nlinarith [hsq_p, hsq_1p, sq_nonneg (√p - √(1 - p))]
  nlinarith [hbound]

private lemma order_half_tsallis_mutual_information_n_one_nonconst (ρ : ℝ) :
    tsallis_order_half_b (1/2) - (1/2)*(tsallis_order_half_b ((1+ρ)/2) + tsallis_order_half_b ((1-ρ)/2))
      = tsallis_order_half_b (1/2) - tsallis_order_half_b ((1-|ρ|)/2) := by
  have hsym : tsallis_order_half_b ((1+ρ)/2) = tsallis_order_half_b ((1-ρ)/2) := by
    rw [order_half_tsallis_mutual_information_n_one_b_symm ((1+ρ)/2)]
    congr 1; ring
  have habs : tsallis_order_half_b ((1-ρ)/2) = tsallis_order_half_b ((1-|ρ|)/2) := by
    by_cases h : 0 ≤ ρ
    · rw [abs_of_nonneg h]
    · have hneg : ρ < 0 := not_le.mp h
      rw [abs_of_neg hneg]
      rw [show (1 - -ρ)/2 = (1+ρ)/2 by ring]
      rw [order_half_tsallis_mutual_information_n_one_b_symm ((1+ρ)/2)]
      congr 1; ring
  rw [hsym, habs]
  ring

private lemma order_half_tsallis_mutual_information_n_one_nonconst' (ρ : ℝ) :
    tsallis_order_half_b (1/2) - (1/2)*(tsallis_order_half_b ((1-ρ)/2) + tsallis_order_half_b ((1+ρ)/2))
      = tsallis_order_half_b (1/2) - tsallis_order_half_b ((1-|ρ|)/2) := by
  rw [add_comm (tsallis_order_half_b ((1-ρ)/2)) (tsallis_order_half_b ((1+ρ)/2))]
  exact order_half_tsallis_mutual_information_n_one_nonconst ρ

open scoped BigOperators in
private lemma order_half_tsallis_mutual_information_n_one_sum_pair (f : (Fin 1 → Bool) → ℝ) :
    ∑ x, f x = f order_half_tsallis_mutual_information_n_one_Z0
      + f order_half_tsallis_mutual_information_n_one_Z1 := by
  have h_univ : (Finset.univ : Finset (Fin 1 → Bool))
      = {order_half_tsallis_mutual_information_n_one_Z0, order_half_tsallis_mutual_information_n_one_Z1} := by decide
  rw [h_univ, Finset.sum_pair (by decide)]

open scoped BigOperators in
private lemma order_half_tsallis_mutual_information_n_one_noise0 (ρ : ℝ) (g : (Fin 1 → Bool) → ℝ) :
    noise_operator 1 ρ g order_half_tsallis_mutual_information_n_one_Z0 =
      ((1+ρ)/2) * g order_half_tsallis_mutual_information_n_one_Z0
        + ((1-ρ)/2) * g order_half_tsallis_mutual_information_n_one_Z1 := by
  unfold noise_operator
  rw [show (∑ x, ((1 + ρ) / 2) ^ (1 - hammingDist x order_half_tsallis_mutual_information_n_one_Z0)
        * ((1 - ρ) / 2) ^ hammingDist x order_half_tsallis_mutual_information_n_one_Z0 * g x)
      = ((1 + ρ) / 2) ^ (1 - hammingDist order_half_tsallis_mutual_information_n_one_Z0 order_half_tsallis_mutual_information_n_one_Z0)
          * ((1 - ρ) / 2) ^ hammingDist order_half_tsallis_mutual_information_n_one_Z0 order_half_tsallis_mutual_information_n_one_Z0
          * g order_half_tsallis_mutual_information_n_one_Z0
        + ((1 + ρ) / 2) ^ (1 - hammingDist order_half_tsallis_mutual_information_n_one_Z1 order_half_tsallis_mutual_information_n_one_Z0)
          * ((1 - ρ) / 2) ^ hammingDist order_half_tsallis_mutual_information_n_one_Z1 order_half_tsallis_mutual_information_n_one_Z0
          * g order_half_tsallis_mutual_information_n_one_Z1 from ?_]
  · simp [hammingDist, order_half_tsallis_mutual_information_n_one_Z0,
      order_half_tsallis_mutual_information_n_one_Z1]
  · have h_univ : (Finset.univ : Finset (Fin 1 → Bool))
        = {order_half_tsallis_mutual_information_n_one_Z0, order_half_tsallis_mutual_information_n_one_Z1} := by decide
    rw [h_univ, Finset.sum_pair (by decide)]

open scoped BigOperators in
private lemma order_half_tsallis_mutual_information_n_one_noise1 (ρ : ℝ) (g : (Fin 1 → Bool) → ℝ) :
    noise_operator 1 ρ g order_half_tsallis_mutual_information_n_one_Z1 =
      ((1+ρ)/2) * g order_half_tsallis_mutual_information_n_one_Z1
        + ((1-ρ)/2) * g order_half_tsallis_mutual_information_n_one_Z0 := by
  unfold noise_operator
  rw [show (∑ x, ((1 + ρ) / 2) ^ (1 - hammingDist x order_half_tsallis_mutual_information_n_one_Z1)
        * ((1 - ρ) / 2) ^ hammingDist x order_half_tsallis_mutual_information_n_one_Z1 * g x)
      = ((1 + ρ) / 2) ^ (1 - hammingDist order_half_tsallis_mutual_information_n_one_Z0 order_half_tsallis_mutual_information_n_one_Z1)
          * ((1 - ρ) / 2) ^ hammingDist order_half_tsallis_mutual_information_n_one_Z0 order_half_tsallis_mutual_information_n_one_Z1
          * g order_half_tsallis_mutual_information_n_one_Z0
        + ((1 + ρ) / 2) ^ (1 - hammingDist order_half_tsallis_mutual_information_n_one_Z1 order_half_tsallis_mutual_information_n_one_Z1)
          * ((1 - ρ) / 2) ^ hammingDist order_half_tsallis_mutual_information_n_one_Z1 order_half_tsallis_mutual_information_n_one_Z1
          * g order_half_tsallis_mutual_information_n_one_Z1 from ?_]
  · simp [hammingDist, order_half_tsallis_mutual_information_n_one_Z0,
      order_half_tsallis_mutual_information_n_one_Z1]; ring
  · have h_univ : (Finset.univ : Finset (Fin 1 → Bool))
        = {order_half_tsallis_mutual_information_n_one_Z0, order_half_tsallis_mutual_information_n_one_Z1} := by decide
    rw [h_univ, Finset.sum_pair (by decide)]

open scoped BigOperators in
/-- Order-1/2 Tsallis mutual information inequality in dimension n = 1. -/
theorem order_half_tsallis_mutual_information_n_one
    (ρ : ℝ) (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 9 / 10)
    (g : (Fin 1 → Bool) → ℝ) (hg : ∀ x, g x = 0 ∨ g x = 1) :
    tsallis_order_half_b ((1 / (2 : ℝ) ^ 1) * ∑ x, g x) -
        ((1 / (2 : ℝ) ^ 1) * ∑ x, tsallis_order_half_b (noise_operator 1 ρ g x)) ≤
      tsallis_order_half_b (1 / 2) - tsallis_order_half_b ((1 - |ρ|) / 2) := by
  have hR : 0 ≤ tsallis_order_half_b (1 / 2) - tsallis_order_half_b ((1 - |ρ|) / 2) := by
    apply sub_nonneg.mpr
    apply order_half_tsallis_mutual_information_n_one_b_le_half
    · nlinarith [abs_nonneg ρ]
    · nlinarith [abs_nonneg ρ]
  have hS : (∑ x, g x) = g order_half_tsallis_mutual_information_n_one_Z0
      + g order_half_tsallis_mutual_information_n_one_Z1 :=
    order_half_tsallis_mutual_information_n_one_sum_pair g
  have hNS : (∑ x, tsallis_order_half_b (noise_operator 1 ρ g x))
      = tsallis_order_half_b (noise_operator 1 ρ g order_half_tsallis_mutual_information_n_one_Z0)
        + tsallis_order_half_b (noise_operator 1 ρ g order_half_tsallis_mutual_information_n_one_Z1) :=
    order_half_tsallis_mutual_information_n_one_sum_pair
      (fun x => tsallis_order_half_b (noise_operator 1 ρ g x))
  rw [hS, hNS, order_half_tsallis_mutual_information_n_one_noise0 ρ g,
    order_half_tsallis_mutual_information_n_one_noise1 ρ g]
  simp only [pow_one]
  rcases hg order_half_tsallis_mutual_information_n_one_Z0 with ha | ha <;>
    rcases hg order_half_tsallis_mutual_information_n_one_Z1 with hb | hb
  · rw [ha, hb]
    simp only [mul_zero, mul_one, add_zero, zero_add]
    rw [order_half_tsallis_mutual_information_n_one_b_zero]
    linarith [hR]
  · rw [ha, hb]
    simp only [mul_zero, mul_one, add_zero, zero_add]
    rw [order_half_tsallis_mutual_information_n_one_nonconst' ρ]
  · rw [ha, hb]
    simp only [mul_zero, mul_one, add_zero, zero_add]
    rw [order_half_tsallis_mutual_information_n_one_nonconst ρ]
  · rw [ha, hb]
    have h2 : (1+ρ)/2 + (1-ρ)/2 = 1 := by ring
    have h3 : (1:ℝ)/2 * (1+1) = 1 := by norm_num
    simp only [mul_zero, mul_one, add_zero, zero_add]
    rw [h2, h3]
    rw [order_half_tsallis_mutual_information_n_one_b_one]
    linarith [hR]
