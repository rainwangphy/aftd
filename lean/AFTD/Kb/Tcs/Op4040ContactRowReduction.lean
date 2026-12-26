import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.Op4040DecayingAngularTransport

/-!
# op4040_contact_row_reduction

Topic: combinatorics   Node: 574f1086d9b1

Provenance: helper lemma. OP-4040, IN-2720. A sufficient condition for interior coefficient signs, motivated by experiment 79072 on the ordinary LP of arXiv:2612.00830.

Let F be a normalized-basis zonal polynomial in dimension at least two, nonnegative on [−1,1] with nonpositive coefficients from p+1 through the cutoff m. At any finite selection of its zeros in the interval take a linear combination of values with unrestricted weights, reflected values and negative angular Laplacian eigenvalue multipliers with nonnegative weights. If this row on the basis is one at j≤min(p,m), zero at all other low indices through m and nonnegative on every strictly negative tail input, then the coefficient of F at j is nonnegative.
-/

open Finset
set_option maxHeartbeats 900000

theorem op4040_contact_row_reduction (d p m j : ℕ) (hd : 2 ≤ d) (jp : j ≤ p) (jm : j ≤ m)
    (f : ℕ → ℝ) (ht : ∀ k, p < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    {ι : Type} (s : Finset ι) (a b c z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ b i ∧ 0 ≤ c i ∧ |z i| ≤ 1 ∧ spherical_zonal_series d m f (z i)=0)
    (R : ℕ → ℝ)
    (hr : ∀ k, R k = ∑ i ∈ s, ((a i-c i*((k:ℝ)*(k+d-2)))*spherical_zonal_term d k (z i)
      + b i*spherical_zonal_term d k (-z i)))
    (hit : R j=1) (low : ∀ k, k ≤ p → k ≤ m → k ≠ j → R k=0)
    (high : ∀ k, p < k → k ≤ m → f k < 0 → 0 ≤ R k) : 0 ≤ f j := by

  have pos : 0 ≤ ∑ k ∈ range (m+1), f k * R k := by
    simp only [hr, mul_sum]
    rw [sum_comm]
    refine sum_nonneg fun i hi => ?_
    obtain ⟨hb, hc, hz, hz0⟩ := hw i hi
    have ang := MixedPropagation.angular d m hd f (z i) hz (fun u hu => by
      rw [← spherical_zonal_series_eq_sum_term, ← spherical_zonal_series_eq_sum_term, hz0]
      exact hF u hu)
    have ref := hF (-z i) (by simpa using hz)
    rw [spherical_zonal_series_eq_sum_term] at hz0 ref
    have key := add_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hc ang))
      (mul_nonneg hb ref)
    have eq : a i * (∑ k ∈ range (m+1), f k * spherical_zonal_term d k (z i)) = 0 :=
      by rw [hz0,mul_zero]
    apply le_trans (le_of_eq eq.symm)
    apply le_trans (le_add_of_nonneg_right key)
    apply le_of_eq
    simp only [mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  have hj : j ∈ range (m+1) := mem_range.mpr (by omega)
  rw [← add_sum_erase _ _ hj, hit, mul_one] at pos
  have others : (∑ k ∈ (range (m+1)).erase j, f k * R k) ≤ 0 := by
    refine sum_nonpos fun k hk => ?_
    obtain ⟨hne,hkm⟩ := mem_erase.mp hk
    have km : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hkm)
    rcases le_or_gt k p with kp|kp
    · rw [low k kp km hne, mul_zero]
    rcases (ht k kp km).eq_or_lt with h|h
    · rw [h,zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg h.le (high k kp km h)
  exact pos.trans (add_le_of_nonpos_right others)
