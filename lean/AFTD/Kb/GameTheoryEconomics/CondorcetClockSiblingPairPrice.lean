import AFTD.Prelude

/-!
# condorcet_clock_sibling_pair_price

Topic: social_choice   Node: eaef8e5f15f6

Provenance: helper lemma. OP-4157, IN-2719, experiment 77202. A lower price for four copies under common information. See state/campaigns/condorcet_four_tools/clock_pair.md.

For a nonnegative finite mixture of conditionally identical survival a and inactive mass b with a at least b, assume that weighting by readiness a minus b gives means of a and a plus b at least x and x plus y, with zero at most y at most x. Then the weighted fourth power difference dominates the mean readiness times (x+y)(x squared plus y squared).
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

open Finset
namespace ClockSiblings

lemma support {x y a b : ℝ} (hy : 0 ≤ y) (hx : y ≤ x) (hb : 0 ≤ b) (ha : b ≤ a) :
    (x+y)*(x^2+y^2) + 2*(x^2-y^2)*(a-x) +
      (2*y^2+(x+y)^2)*(a+b-x-y) ≤ (a+b)*(a^2+b^2) := by
  have x0 := hy.trans hx
  have a0 := hb.trans ha
  have t (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
      0 ≤ (c-d)^2*(c+2*d) := by positivity
  linarith only [t a x a0 x0,t b y hb hy,t (a+b) (x+y) (by positivity) (by positivity)]

end ClockSiblings

theorem condorcet_clock_sibling_pair_price
    {Ω : Type*} [Fintype Ω] (w a b : Ω → ℝ) (x y : ℝ)
    (hy : 0 ≤ y) (hx : y ≤ x)
    (nonneg : ∀ i, 0 ≤ w i ∧ 0 ≤ b i ∧ b i ≤ a i)
    (survival : 0 ≤ ∑ i, w i * (a i-b i) * (a i-x))
    (pair : 0 ≤ ∑ i, w i * (a i-b i) * (a i+b i-x-y)) :
    (∑ i, w i * (a i-b i)) * ((x+y)*(x^2+y^2)) ≤
      ∑ i, w i * (a i^4-b i^4) := by
  have e : 0 ≤ 2*(x^2-y^2) := by nlinarith
  have f : 0 ≤ 2*y^2+(x+y)^2 := by positivity
  have g := mul_nonneg survival e
  have h := mul_nonneg pair f
  refine le_trans (le_add_of_nonneg_right (add_nonneg g h)) ?_
  simp only [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨wi,bi,ai⟩ := nonneg i
  have d := mul_le_mul_of_nonneg_left (ClockSiblings.support hy hx bi ai)
    (mul_nonneg wi (sub_nonneg.mpr ai))
  linarith only [d]
