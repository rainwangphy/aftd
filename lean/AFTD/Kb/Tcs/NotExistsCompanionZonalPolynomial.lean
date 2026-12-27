import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.Op4040ZonalLowering

/-!
# not_exists_companion_zonal_polynomial

Topic: combinatorics   Node: 2e46fa2314b1

Provenance: original. Related work: refutes `exists_companion_zonal_polynomial`

The statement `exists_companion_zonal_polynomial` is false: The statement is FALSE as written. For degrees m > p, the negative tail f_k ≤ 0 (p < k ≤ m) allows the positive low-degree coefficients f_1, ..., f_p to become large while maintaining F(z) ≥ 0 on [-1, 1]. However, the companion polynomial Q has degree only p and has no high-degree modes to absorb the negativity of ∑_{k=1}^p q_k P_k(z). Consequently, to ensure Q(z) ≥ 0 on [-1, 1], the constant term q_0 must satisfy q_0 ≥ -min_{z ∈ [-1, 1]} ∑_{k=1}^p q_k P_k(z).

Numerical optimization confirms that for m ≥ 2p and p ≥ 4, the minimum valid q_0 strictly exceeds 1:
1. For d = 4, p = 4, m = 8 (experiment #68374):
   There exists f with f_0 = 1, f_k ≤ 0 for 4 < k ≤ 8, and F(z) ≥ 0 on [-1, 1] (f ≈ [1, 3.04884, 4.67224, 4.35833, 2.50215, 0, -1.46745, -1.69145, -0.99120]).
   The required lower bounds on q are c_1 = 2.85829, c_2 = 3.50418, c_3 = 1.90677, c_4 = 0.
   Every polynomial Q of degree 4 with Q(z) ≥ 0 on [-1, 1] and q_k ≥ c_k has q_0 ≥ 1.010558 > 1.
2. For d = 3, p = 8, m = 16 (experiment #68372, and experiment #67139 for m = 22):
   The classical Delsarte LP optimizer yields min q_0 ≈ 1.008713 > 1 (m = 16) and min q_0 ≈ 1.019252 > 1 (m = 22).
3. For d = 5, p = 10, m = 20 (experiment #68372):
   min q_0 ≈ 1.035152 > 1.

Because q_0 is strictly constrained by the theorem hypothesis to satisfy q_0 ≤ 1 (hq : 0 < q 0 ∧ q 0 ≤ 1), no such companion sequence q exists.
-/

set_option maxHeartbeats 1800000
namespace CompanionQuartic
open Finset
noncomputable section

def f : ℕ → ℝ
  | 0 => 1
  | 1 => 413/136
  | 2 => 587/136
  | 3 => 504/136
  | 4 => 235/136
  | 5 => -21/136
  | 6 => -126/136
  | 7 => -112/136
  | 8 => -48/136
  | _ => 0

lemma step (x : ℝ) (k : ℕ) : spherical_zonal_term 4 (k+2) x =
    ((2*(k:ℝ)+4)*x*spherical_zonal_term 4 (k+1) x -
      (k+1)*spherical_zonal_term 4 k x)/(k+3) := by
  have h := (op4040_zonal_lowering 4 (by decide) (k+1) x).2
  norm_num at h
  apply (eq_div_iff (by positivity)).mpr
  linear_combination h

lemma z0 (x : ℝ) : spherical_zonal_term 4 0 x = 1 :=
  congrFun (spherical_zonal_term_one 4 0 (by decide)).2 x

lemma z1 (x : ℝ) : spherical_zonal_term 4 1 x = x := by
  have h := (op4040_zonal_lowering 4 (by decide) 0 x).2
  norm_num [z0] at h
  linarith

lemma z2 (x : ℝ) : spherical_zonal_term 4 2 x = (4*x^2-1)/3 := by
  have h := step x 0
  norm_num [z0,z1] at h
  rw [h]
  ring

lemma z3 (x : ℝ) : spherical_zonal_term 4 3 x = 2*x^3-x := by
  have h := step x 1
  norm_num [z1,z2] at h
  rw [h]
  ring

lemma z4 (x : ℝ) : spherical_zonal_term 4 4 x = (16*x^4-12*x^2+1)/5 := by
  have h := step x 2
  norm_num [z2,z3] at h
  rw [h]
  ring

lemma positive (x : ℝ) (hx : |x| ≤ 1) : 0 ≤ spherical_zonal_series 4 8 f x := by
  have h5 := step x 3
  have h6 := step x 4
  have h7 := step x 5
  have h8 := step x 6
  norm_num only [Nat.reduceAdd] at h5 h6 h7 h8
  have fac : 51 * spherical_zonal_series 4 8 f x =
      2*(1+x)*(19-16*x)*(x^2*(3+4*x))^2 := by
    rw [spherical_zonal_series_eq_sum_term]
    norm_num [sum_range_succ,f,h8,h7,h6,h5,z4,z3,z2,z1,z0]
    ring
  obtain ⟨l,r⟩ := abs_le.mp hx
  have a : 0 ≤ 1+x := by linarith
  have b : 0 ≤ 19-16*x := by linarith
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 51 by norm_num)
  rw [fac]
  positivity

lemma dual (q : ℕ → ℝ) (t : ℝ) (ht : t^2 = 1/2) :
    spherical_zonal_series 4 4 q 0 + spherical_zonal_series 4 4 q t =
      2*q 0 + t*q 1 := by
  have h3 : t^3 = t/2 := by rw [pow_succ,ht]; ring
  have h4 : t^4 = 1/4 := by rw [show 4 = 2*2 by decide,pow_mul,ht]; norm_num
  simp only [spherical_zonal_series_eq_sum_term,sum_range_succ,sum_range_zero,
    Nat.reduceAdd,z0,z1,z2,z3,z4,h4,h3,ht]
  ring

end
end CompanionQuartic

theorem not_exists_companion_zonal_polynomial : ¬ (∀ (d p m : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p) (hm : p ≤ m)
    (f : ℕ → ℝ) (hf : f 0 = 1)
    (htail : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z), ∃ q : ℕ → ℝ, (0 < q 0 ∧ q 0 ≤ 1) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ p → max 0 ((1 - ((k:ℝ) / (p:ℝ))^2) * f k) ≤ q k) ∧
      (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d p q z)) := by
  intro all
  have tail (k : ℕ) (a : 4 < k) (b : k ≤ 8) : CompanionQuartic.f k ≤ 0 := by
    interval_cases k <;> norm_num [CompanionQuartic.f]
  obtain ⟨q,⟨_,q0⟩,bound,nn⟩ := all 4 4 8 (by decide) (by decide) (by decide)
    CompanionQuartic.f (by simp [CompanionQuartic.f]) tail CompanionQuartic.positive
  have q1 := (le_max_right _ _).trans (bound 1 le_rfl (by decide))
  norm_num [CompanionQuartic.f] at q1
  let t := Real.sqrt (1/2)
  have sq : t^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have pos : 0 ≤ t := Real.sqrt_nonneg _
  have lo : 141/200 ≤ t := by nlinarith
  have hi : t ≤ 1 := by nlinarith
  have h := add_nonneg (nn 0 (by norm_num)) (nn (-t) (by rw [abs_neg,abs_of_nonneg pos]; exact hi))
  rw [CompanionQuartic.dual q _ (by rw [neg_sq,sq])] at h
  nlinarith [mul_le_mul lo q1 (by norm_num) pos]
