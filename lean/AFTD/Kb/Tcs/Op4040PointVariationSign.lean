import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040ZonalVariation
import AFTD.Kb.Tcs.Op4040FirstTwoSigns
import AFTD.Kb.Tcs.Op4040ZonalLowering
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial

/-!
# op4040_point_variation_sign

Topic: combinatorics   Node: 7023d5d4d6e2

Provenance: helper lemma. OP-4040, IN-2560. Proposed variations of the ordinary design LP in arXiv:2612.00830 for use with the unequal-radius transfer. Experiments 73480, 73567 and 73585 through 73588. See the tool design_point_variation.

Let d≥2 and 1≤j≤p≤m. Suppose a normalized nonnegative zonal polynomial F through degree m maximizes the value at one with nonpositive coefficients above p, and its coefficients from 1 through j−1 are nonnegative. Suppose a matrix M through m acts on each basis mode Z_k by multiplication by Z_j−1 plus B(z)(1−z²) times differentiation and (1−z) times a finite sum of evaluations at points of the interval with nonnegative weights A_i(z). Suppose M_00 is negative. In row zero and every row above p require each off-diagonal entry to be nonpositive in input columns below j, nonnegative in column j and columns above p, and zero in remaining columns. Then f_j is strictly positive.
-/

open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500
namespace ZonalShift

lemma rowSign (p m j : ℕ) (f b : ℕ → ℝ)
    (hf : f 0=1) (hl : ∀ k : ℕ, 1 ≤ k → k < j → 0 ≤ f k)
    (hj : f j ≤ 0) (ht : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (cond : ∀ k ≤ m, f k=0 ∨ (k<j ∧ b k ≤ 0) ∨
      ((k=j ∨ p<k) ∧ 0 ≤ b k) ∨ b k = 0) :
    (∑ k ∈ range (m+1), f k*b k) ≤ b 0 := by
  rw [sum_range_succ',hf,one_mul]
  apply add_le_of_nonpos_left
  refine sum_nonpos fun k hk => ?_
  have h : k+1 ≤ m := mem_range.mp hk
  rcases cond (k+1) h with e|⟨l,r⟩|⟨e,r⟩|e
  · rw [e,zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos (hl _ (by omega) l) r
  · apply mul_nonpos_of_nonpos_of_nonneg _ r
    rcases e with e|e
    · rw [e];exact hj
    exact ht _ e h
  rw [e,mul_zero]

lemma tangential (d m : ℕ) (f : ℕ → ℝ)
    (hf : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (z : ℝ) (hz : |z| ≤ 1) (h : spherical_zonal_series d m f z=0) :
    (1-z^2)*(∑ k ∈ range (m+1), f k * deriv (spherical_zonal_term d k) z)=0 := by
  rcases hz.eq_or_lt with eq|lt
  · rw [←sq_abs z,eq]; ring
  have lm : IsLocalMin (spherical_zonal_series d m f) z := by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp lt).1 (abs_lt.mp lt).2] with x hx
    exact h.le.trans (hf x (abs_le.mpr ⟨hx.1.le,hx.2.le⟩))
  have dd : HasDerivAt (spherical_zonal_series d m f)
      (∑ k ∈ range (m+1), f k * deriv (spherical_zonal_term d k) z) z :=
    HasDerivAt.fun_sum (u := range (m+1)) fun k _ => ((smooth d k z).hasDerivAt).const_mul (f k)
  rw [←dd.deriv,lm.deriv_eq_zero,mul_zero]
end ZonalShift

theorem op4040_point_variation_sign (d p m j N : ℕ) (hd : 2 ≤ d) (hj : 1 ≤ j) (jp : j ≤ p) (hm : p ≤ m)
    (f : ℕ → ℝ) (hf : f 0 = 1)
    (hl : ∀ k : ℕ, 1 ≤ k → k < j → 0 ≤ f k)
    (ht : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (best : ∀ g : ℕ → ℝ, g 0 = 1 → (∀ k : ℕ, p < k → k ≤ m → g k ≤ 0) →
      (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m g z) →
      spherical_zonal_series d m g 1 ≤ spherical_zonal_series d m f 1)
    (M : ℕ → ℕ → ℝ) (x : Fin N → ℝ) (A : Fin N → ℝ → ℝ) (B : ℝ → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (ha : ∀ i z, |z| ≤ 1 → 0 ≤ A i z)
    (he : ∀ k ≤ m, ∀ z : ℝ, |z| ≤ 1 →
      spherical_zonal_series d m (fun l => M l k) z =
        (spherical_zonal_term d j z-1)*spherical_zonal_term d k z +
        B z*((1-z^2)*deriv (spherical_zonal_term d k) z) +
        (1-z)*(∑ i, A i z*spherical_zonal_term d k (x i)))
    (h0 : M 0 0 < 0)
    (hs : ∀ l ≤ m, l=0 ∨ p<l → ∀ k ≤ m, k≠l →
      (k<j ∧ M l k ≤ 0) ∨ ((k=j ∨ p<k) ∧ 0 ≤ M l k) ∨ M l k=0) :
    0 < f j := by
  by_contra! nf
  let h := fun l => ∑ k ∈ range (m+1), f k * M l k
  have val (z : ℝ) (hz : |z| ≤ 1) : spherical_zonal_series d m h z =
      (spherical_zonal_term d j z-1)*spherical_zonal_series d m f z +
      B z*((1-z^2)*(∑ k ∈ range (m+1), f k*deriv (spherical_zonal_term d k) z)) +
      (1-z)*(∑ i, A i z*spherical_zonal_series d m f (x i)) := by
    have base : spherical_zonal_series d m h z =
        ∑ k ∈ range (m+1), f k * spherical_zonal_series d m (fun l => M l k) z := by
      simp only [spherical_zonal_series_eq_sum_term,h,sum_mul,mul_sum,mul_assoc]
      rw [sum_comm]
    rw [base]
    have corr : (∑ i, A i z*spherical_zonal_series d m f (x i)) =
        ∑ k ∈ range (m+1), f k*(∑ i, A i z*spherical_zonal_term d k (x i)) := by
      simp only [spherical_zonal_series_eq_sum_term,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
    rw [corr,spherical_zonal_series_eq_sum_term]
    simp only [mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [he k (Nat.le_of_lt_succ (mem_range.mp hk)) z hz]
    simp only [←mul_sum]
    <;> ring
  have hzero : spherical_zonal_series d m h 1=0 := by
    rw [val 1 (by simp),(spherical_zonal_term_one d j hd).1]
    ring
  have tail (l : ℕ) (pl : p<l) (lm : l ≤ m) (fl : f l=0) : h l ≤ 0 := by
    have q := hs l lm (.inr pl)
    refine (ZonalShift.rowSign p m j f (M l) hf hl nf ht ?_).trans ?_
    · intro k hk
      by_cases e : k=l
      · exact .inl (e.symm ▸ fl)
      exact .inr (q k hk e)
    rcases q 0 (by omega) (by omega) with h|h|h
    · exact h.2
    · omega
    exact h.le
  have pos := op4040_zonal_variation d p m hd f hf ht hF best h tail hzero (by
    intro z hz he
    rw [val z hz,he,ZonalShift.tangential _ _ _ hF z hz he,mul_zero,mul_zero,zero_add,zero_add]
    exact mul_nonneg (sub_nonneg.mpr (abs_le.mp hz).2)
      (sum_nonneg fun i _ => mul_nonneg (ha i z hz) (hF _ (hx i))))
  apply h0.not_ge
  refine pos.trans (ZonalShift.rowSign p m j f (M 0) hf hl nf ht ?_)
  intro k hk
  by_cases e : k=0
  · subst k
    exact .inr (.inl ⟨hj,h0.le⟩)
  exact .inr (hs 0 (by omega) (.inl rfl) k hk e)
