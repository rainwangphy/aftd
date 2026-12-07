import AFTD.Prelude

/-!
# water_filling_reserved_energy_separation

Topic: approximation   Node: abd45c3df1c0

Provenance: helper lemma. Intermediate lemma for OP-2336 and the water-filling relaxation of arXiv:2611.30731, Sections 2–3.

When a fraction between one third and one half of the machines is reserved, the two pool energy estimates beat the greedy energy at a near-extremal normalized prefix. Work and squared loads are per machine.
-/

open Finset
open scoped BigOperators Pointwise

theorem water_filling_reserved_energy_separation (q r T B Z Q w A E : ℝ)
    (hq0 : 28/100 ≤ q) (hq1 : q ≤ 30/100)
    (hr0 : 1/3 ≤ r) (hr1 : r ≤ 1/2)
    (hT : T ≤ 7/4) (hwork : |T-B-1| ≤ 1/500)
    (hbig : |B-(1+Real.sqrt 2)*q| ≤ 1/500)
    (hQ : Q-Z ≤ 1/10^12)
    (hw0 : 0 ≤ w) (hw : w ≤ 3/10000)
    (hA : 1+2*B+Z-1/500 ≤ A)
    (hE : E ≤ Q+(T-B)^2/(1-r)+2*B*w/(r-q)+2*T*w/r) :
    E+3/10 ≤ A := by
  have v2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have v0 := Real.sqrt_nonneg (2:ℝ)
  have vlo : 1414/1000 ≤ Real.sqrt 2 := by nlinarith
  have vhi : Real.sqrt 2 ≤ 1415/1000 := by nlinarith
  have hb := abs_le.mp hbig
  have ht := abs_le.mp hwork
  have b0 : 67/100 ≤ B := by nlinarith [mul_nonneg (sub_nonneg.mpr vlo) (by linarith : 0 ≤ q)]
  have b1 : B ≤ 74/100 := by nlinarith [mul_nonneg (sub_nonneg.mpr vhi) (by linarith : 0 ≤ q)]
  have hsq : (T-B)^2/(1-r) ≤ 201/100 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-r)]
    nlinarith [mul_nonneg (show 0 ≤ 501/500-(T-B) by linarith) (show 0 ≤ 501/500+(T-B) by linarith)]
  have cross : 2*B*w/(r-q) ≤ 14/1000 := by
    rw [div_le_iff₀ (by linarith : 0 < r-q)]
    nlinarith [mul_le_mul_of_nonneg_right b1 hw0]
  have c' : 2*T*w/r ≤ 4/1000 := by
    rw [div_le_iff₀ (by linarith : 0 < r)]
    nlinarith [mul_le_mul_of_nonneg_right hT hw0]
  linarith
