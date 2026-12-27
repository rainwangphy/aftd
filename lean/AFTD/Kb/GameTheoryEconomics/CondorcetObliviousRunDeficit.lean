import AFTD.Prelude

/-!
# condorcet_oblivious_run_deficit

Topic: social_choice   Node: a64ed515bc2e

Provenance: helper lemma. OP-4157, IN-2930. Step for the one-voter sampling question in state/campaigns/condorcet_oblivious_sampling_ceiling.md. Tests a proposed coupling or association principle for condorcet_oblivious_sampling_ceiling.

Given positive reals h,m with h^4 > 2/125, some natural r and some η > 0 work for every finite probability space with mass d, every pair of real functions u ≥ m and p ≥ 0, and every real δ < η. If E[(up)^4] ≤ (2/125)^r + 5δ then E[p] < h^(r+1).
-/

open Finset
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem condorcet_oblivious_run_deficit (h m : ℝ) (hh : 0 < h) (hm : 0 < m) (hc : 2/125 < h^4) :
    ∃ r : ℕ, ∃ η : ℝ, 0 < η ∧
      ∀ {Ω : Type} [Fintype Ω] (d u p : Ω → ℝ) (δ : ℝ),
      (∀ i, 0 ≤ d i) → (∑ i, d i = 1) →
      (∀ i, m ≤ u i) → (∀ i, 0 ≤ p i) → δ < η →
      (∑ i, d i * (u i * p i)^4 ≤ (2/125 : ℝ)^r + 5*δ) →
      ∑ i, d i * p i < h^(r+1) := by
  have hc' : 2/125 / h^4 < 1 := (div_lt_one (by positivity)).mpr hc
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one (show 0 < (m*h)^4 by positivity) hc'
  rw [div_pow, div_lt_iff₀ (by positivity)] at hr
  have e : (m*h^(r+1))^4 = (m*h)^4 * (h^4)^r := by
    rw [pow_succ h r, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm r 4]
    ring
  let z := m*h^(r+1)
  have hz : 0 < z := by unfold z; positivity
  have hz4 : (2/125 : ℝ)^r < z^4 := by rwa [← e] at hr
  refine ⟨r, (z^4-(2/125 : ℝ)^r)/5, by linarith, ?_⟩
  intro Ω inst d u p δ hd hs hu hp hδ hbound
  by_contra! hge
  have lt : ∑ i, d i * (u i * p i)^4 < z^4 := by linarith
  have lo : z ≤ ∑ i, d i * (u i * p i) := by
    refine le_trans (mul_le_mul_of_nonneg_left hge hm.le) ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hu i) (hp i)) (hd i)
  have step (i : Ω) : 4*z^3*(d i*(u i*p i)) ≤
      d i*(u i*p i)^4 + 3*z^4*d i := by
    have hui := hm.le.trans (hu i)
    have hpi := hp i
    have hq := mul_nonneg (hd i) (mul_nonneg (sq_nonneg (u i*p i-z))
      (show 0 ≤ (u i*p i)^2+2*(u i*p i)*z+3*z^2 by positivity))
    linarith only [hq]
  have hq := sum_le_sum (s := univ) fun i _ => step i
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hs] at hq
  linarith only [hq, lt, mul_le_mul_of_nonneg_left lo (show 0 ≤ 4*z^3 by positivity)]
