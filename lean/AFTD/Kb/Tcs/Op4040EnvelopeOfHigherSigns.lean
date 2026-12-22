import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040FixedCutoffOptimum
import AFTD.Kb.Tcs.Op4040FirstTwoSigns
import AFTD.Kb.Tcs.Op4040OddOrderLift
import AFTD.Kb.Tcs.SphericalZonalSeries

/-!
# op4040_envelope_of_higher_signs

Topic: combinatorics   Node: 67ab5ac52864

Provenance: helper lemma. OP-4040, IN-2560. Optimization approach to the signed coefficients in the ordinary spherical design bound of arXiv:2612.00830, for the distance potential question in arXiv:2612.17520. See op4040_nonnegative_low_envelope.

For d≥2 and m≥p≥2 suppose each maximizing design test in the ordinary fixed cutoff program has nonnegative coefficients in degrees 3≤k<p for which p or k is even. Then any nonnegative zonal polynomial of mean one through degree m with nonpositive tail above p has a replacement of some cutoff n≥p that is nonnegative, has mean one, nonpositive tail, nonnegative coefficients in degrees 1 through p−1 and at least as large a value at one.
-/

set_option maxHeartbeats 1500000

theorem op4040_envelope_of_higher_signs
    (d p m : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p) (hm : p ≤ m)
    (signs : ∀ a : ℕ → ℝ, a 0 = 1 → (∀ k : ℕ, p < k → k ≤ m → a k ≤ 0) →
      (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m a z) →
      (∀ b : ℕ → ℝ, b 0 = 1 → (∀ k : ℕ, p < k → k ≤ m → b k ≤ 0) →
        (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m b z) →
        spherical_zonal_series d m b 1 ≤ spherical_zonal_series d m a 1) →
      ∀ k : ℕ, 3 ≤ k → k < p → (p%2=0 ∨ k%2=0) → 0 ≤ a k)
    (f : ℕ → ℝ) (hf : f 0 = 1)
    (htail : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z) :
    ∃ (n : ℕ) (g : ℕ → ℝ), p ≤ n ∧ g 0 = 1 ∧
      (∀ k : ℕ, 1 ≤ k → k < p → 0 ≤ g k) ∧
      (∀ k : ℕ, p < k → k ≤ n → g k ≤ 0) ∧
      (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d n g z) ∧
      spherical_zonal_series d m f 1 ≤ spherical_zonal_series d n g 1 := by
  obtain ⟨a,h0,ht,hA,best⟩ := op4040_fixed_cutoff_optimum d p m hd
  have l := best f hf htail hF
  have low (k : ℕ) (hk : 1 ≤ k) (kp : k < p) (e : p%2=0 ∨ k%2=0) : 0 ≤ a k := by
    by_cases h : 3 ≤ k
    · exact signs a h0 ht hA best k h kp e
    obtain ⟨h1,h2⟩ := op4040_first_two_signs d p m hd hp hm a h0 ht hA best
    rcases (show k=1 ∨ k=2 by omega) with rfl|rfl <;> assumption
  by_cases he : p%2=0
  · exact ⟨m,a,hm,h0,fun k hk kp => low k hk kp (.inl he),ht,hA,l⟩
  obtain ⟨g,g0,gl,gt,gF,le⟩ := op4040_odd_order_lift d p m hd (by omega) a h0
    (fun k hk kp e => low k hk kp (.inr e)) (fun k pk km _ => ht k pk km) hA
  exact ⟨m+1,g,by omega,g0,gl,gt,gF,l.trans le⟩
