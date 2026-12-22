import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040OptimizerFirstLower
import AFTD.Kb.Tcs.Op4040ThirdSignOfFirst
import AFTD.Kb.Tcs.Op4040FirstTwoSigns
import AFTD.Kb.Tcs.SphericalZonalSeries

/-!
# op4040_third_sign_chord_range

Topic: combinatorics   Node: 2e4e54af4624

Provenance: helper lemma. OP-4040, IN-2573. The ordinary design LP in arXiv:2612.00830, for the unequal-radius extension of arXiv:2612.17520. Uses the contact quadrature and angular resolvent argument of op4040_third_sign_large_order. Computations 73799 and 73831.

Let d≥2 and m≥p≥4 be integers. At fixed d,p,m suppose F is a spherical zonal series through degree m with coefficients f(k) in dimension d and maximizes the value at one among those with f(0)=1, f(k)≤0 for p<k≤m and nonnegative values throughout [−1,1]. If d=2 or if d≥4 and p≥4d, then the degree three coefficient f(3) is nonnegative.
-/

namespace DesignMass
set_option maxHeartbeats 2600000

lemma chord_price (D p m : ℝ) (hd : 4 ≤ D) (hp : 4*D ≤ p) (hm : p ≤ m) :
    let a := 1/2 - (D-2)*(D-4)/(2*(2*p+D-4)*(2*m+D-4))
    let g := (D-2)*p*m/((2*p+D-4)*(2*m+D-4))
    let b := min (a-1/4) (1/4 - (D-2)*(D-4)/(4*(2*p+D-4)*(2*p+D-2)))
    g + a ≤ D*b := by
  dsimp only
  let P := 2*p+D-4
  let M := 2*m+D-4
  have P0 : 0 < P := by unfold P; linarith
  have M0 : 0 < M := by unfold M; linarith
  have D0 : 0 < D := by linarith
  have m0 : 0 < m := by linarith
  have p0 : 0 < p := by linarith
  have l : 0 ≤ (D-2)*(D-4) := mul_nonneg (by linarith) (by linarith)
  have paid : (D-2)*p*m/(P*M) + (1/2 - (D-2)*(D-4)/(2*P*M)) ≤
      D*(1/4 - (D-2)*(D-4)/(4*P*D)) := by
    have h : (D-2)*p*m/(P*M) ≤ (D-2)*p/(2*P) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have r : 0 ≤ (D-2)*p*P := mul_nonneg (mul_nonneg (by linarith) p0.le) P0.le
      linarith only [mul_le_mul_of_nonneg_left (show 2*m ≤ M by unfold M;linarith) r]
    have e : (D-2)*p/(2*P)+1/2 = D/4-(D-2)*(D-4)/(4*P) := by
      field_simp
      unfold P
      ring
    rw [show D*(1/4 - (D-2)*(D-4)/(4*P*D))=D/4-(D-2)*(D-4)/(4*P) by field_simp]
    linarith only [h,e,div_nonneg l (show 0 ≤ 2*P*M by positivity)]
  apply paid.trans
  apply mul_le_mul_of_nonneg_left _ D0.le
  refine le_min ?_ ?_
  · have h := div_le_div_of_nonneg_left l (show 0 < 4*P*D by positivity)
      (show 4*P*D ≤ 2*P*M by nlinarith only [mul_le_mul_of_nonneg_left (show 2*D ≤ M by unfold M;linarith) P0.le])
    dsimp [P,M] at h ⊢
    linarith only [h]
  · apply sub_le_sub_left
    apply div_le_div_of_nonneg_left l (by positivity)
    change 4*P*D ≤ 4*P*(2*p+D-2)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end DesignMass

theorem op4040_third_sign_chord_range (d p m : ℕ) (hd : 2 ≤ d) (hp : 4 ≤ p) (hm : p ≤ m)
    (f : ℕ → ℝ) (hf : f 0 = 1)
    (ht : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (best : ∀ h : ℕ → ℝ, h 0 = 1 → (∀ k : ℕ, p < k → k ≤ m → h k ≤ 0) →
      (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m h z) →
      spherical_zonal_series d m h 1 ≤ spherical_zonal_series d m f 1)
    (hr : d = 2 ∨ (4 ≤ d ∧ 4*d ≤ p)) :
    0 ≤ f 3 := by
  rcases hr with rfl|⟨hd',hp'⟩
  · apply op4040_third_sign_of_first 2 p m hd (by decide) hp hm f hf ht hF best (1/2) 0
    all_goals norm_num
  have dr : 4 ≤ (d:ℝ) := by exact_mod_cast hd'
  have pr : 4*(d:ℝ) ≤ p := by exact_mod_cast hp'
  have mr : (p:ℝ) ≤ m := by exact_mod_cast hm
  have d0 : 0 < (d:ℝ) := by linarith
  have p0 : 0 < (p:ℝ) := by linarith
  have m0 : 0 < (m:ℝ) := by linarith
  let A := 3*(p:ℝ)^2+3*(d-1)*p+((d:ℝ)-1)^2
  have hA : ((d:ℝ)-1)*A ≤ (p:ℝ)^3 := by
    let x := (d:ℝ)-1
    let y := (p:ℝ)-4*x
    have x0 : 0 < x := by unfold x;linarith
    have y0 : 0 < y := by unfold y x;linarith
    apply sub_nonneg.mp
    rw [show (p:ℝ)^3-((d:ℝ)-1)*A = 3*x^3+21*x^2*y+9*x*y^2+y^3 by
       unfold A y x;ring]
    positivity
  have base := op4040_optimizer_first_lower d p m hd (by omega) hm f hf ht hF best
  have h1 := (op4040_first_two_signs d p m hd (by omega) hm f hf ht hF best).1
  have low : (d:ℝ)/2 ≤ f 1 := by
    apply le_of_mul_le_mul_left _ (pow_pos p0 3)
    change (d:ℝ)*p^3 ≤ ((p:ℝ)^3+(d-1)*A)*f 1 at base
    linarith only [base,mul_le_mul_of_nonneg_right hA h1]
  let a := 1/2 - ((d:ℝ)-2)*(d-4)/(2*(2*p+d-4)*(2*m+d-4))
  let g := ((d:ℝ)-2)*p*m/((2*p+d-4)*(2*m+d-4))
  let b := min (a-1/4) (1/4 - ((d:ℝ)-2)*(d-4)/(4*(2*p+d-4)*(2*p+d-2)))
  have h : g+a ≤ d*b := DesignMass.chord_price d p m dr pr mr
  have g0 : 0 ≤ g := by
    have : 0 ≤ (d:ℝ)-2 := by linarith
    have : 0 < 2*(p:ℝ)+d-4 := by linarith
    have : 0 < 2*(m:ℝ)+d-4 := by linarith
    have : 0 ≤ (d:ℝ)-4 := by linarith
    unfold g
    positivity
  apply op4040_third_sign_of_first d p m hd (by omega) hp hm f hf ht hF best a g rfl rfl
  have cost : g ≤ (b-(a-g)/d)*((d:ℝ)/2) := by
    field_simp
    linarith
  exact cost.trans (mul_le_mul_of_nonneg_left low
    (nonneg_of_mul_nonneg_left (g0.trans cost) (by positivity)))
