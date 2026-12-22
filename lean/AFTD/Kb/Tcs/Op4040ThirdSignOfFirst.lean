import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040CubicChordBound
import AFTD.Kb.Tcs.Op4040ContactQuadrature
import AFTD.Kb.Tcs.Op4040ZonalContact
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalTerm

/-!
# op4040_third_sign_of_first

Topic: combinatorics   Node: 621596b7bb30

Provenance: helper lemma. OP-4040, session IN-2573. Contact quadrature for the design LP of arXiv:2612.00830, toward the unequal-radius extension of the question in arXiv:2612.17520. Chord calculations in 73791 and 73792. See the strategy in op4040_third_sign_large_order.

Let d≥2 with d≠3 and m≥p≥4. Let F(t) be the spherical zonal series in dimension d with coefficients f through degree m. Assume f(0)=1, f(k)≤0 for p<k≤m, and F≥0 on [−1,1]. Suppose F maximizes F(1) among all tests with these same conditions at fixed d,p,m. Write P = 2p+d−4, M = 2m+d−4, a = 1/2 − (d−2)(d−4)/(2PM), g = (d−2)pm/(PM) and B = 1/4 − (d−2)(d−4)/(4P(P+2)). If g ≤ (min(a−1/4,B) − (a−g)/d) times the coefficient f(1) of degree one, then the coefficient f(3) of degree three is nonnegative.
-/

theorem op4040_third_sign_of_first (d p m : ℕ) (hd : 2 ≤ d) (hn : d ≠ 3)
    (hp : 4 ≤ p) (hm : p ≤ m)
    (f : ℕ → ℝ) (hf : f 0 = 1)
    (ht : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (best : ∀ h : ℕ → ℝ, h 0 = 1 → (∀ k : ℕ, p < k → k ≤ m → h k ≤ 0) →
      (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m h z) →
      spherical_zonal_series d m h 1 ≤ spherical_zonal_series d m f 1)
    (a g : ℝ)
    (ha : a = 1/2 - ((d:ℝ)-2)*(d-4)/(2*(2*p+d-4)*(2*m+d-4)))
    (hg : g = ((d:ℝ)-2)*p*m/((2*p+d-4)*(2*m+d-4)))
    (hl : g ≤ (min (a-1/4) (1/4 - ((d:ℝ)-2)*(d-4)/(4*(2*p+d-4)*(2*p+d-2)))
      - (a-g)/d)*f 1) :
    0 ≤ f 3 := by
  classical
  obtain ⟨ι,s,w,z,hw,hw1,hu,_⟩ := op4040_contact_quadrature d p m hd f hf ht hF best
  let b := min (a-1/4) (1/4 - ((d:ℝ)-2)*(d-4)/(4*(2*p+d-4)*(2*p+d-2)))
  have lb : b ≤ a-1/4 := min_le_left _ _
  have v := op4040_cubic_chord_bound d p m hd hn hp hm f hf ht hF s w z hw hw1 hu a g b
    ha hg (min_le_right _ _)
  have z0 : 0 ≤ g + ((a-g)/d-b)*f 1 + (6/((d:ℝ)*(d+2)))*f 3 := by
    refine le_trans ?_ v
    exact Finset.sum_nonneg fun i hi => by
      obtain ⟨wi,zi,eq⟩ := hw i hi
      refine mul_nonneg wi (mul_nonneg (by nlinarith only [lb,sq_nonneg (z i+1/2)]) ?_)
      rcases eq with eq|eq
      · simp [eq]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sub_nonneg.mpr (abs_le.mp zi).2))
        (op4040_zonal_contact d m hd f hF _ zi eq)
  change g ≤ (b-(a-g)/d)*f 1 at hl
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 6/((d:ℝ)*(d+2)))
  linarith only [z0,hl]
