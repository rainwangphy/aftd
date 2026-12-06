import AFTD.Prelude
import AFTD.Kb.Physics.DvSpSchmidtLossPowerRatioStrict

/-!
# dv_sp_schmidt_loss_scaled_add_strict

Topic: quantum_mechanics   Node: 1c596409db73

Provenance: helper lemma.

For s>1 and positive x,y,z, if the Schmidt loss at z is the sum of the Schmidt losses at x and y, then the scaled losses at sx and sy sum to less than the scaled loss at sz.
-/

open Set
namespace DvSpSchmidtLossWork
theorem dvTmpF_strictAnti : StrictAntiOn dvTmpF (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro x hx
    exact (dvTmpF_deriv x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 0 < x := by simpa using hx
    rw [(dvTmpF_deriv x hx').deriv]
    have hz := dvTmpZ_props x hx'
    exact div_neg_of_neg_of_pos (by linarith [hz.2]) hz.1

theorem dvTmp_scaled_add (s x y z : ℝ) (hs : 1 < s)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hsum : dvTmpF z = dvTmpF x + dvTmpF y) :
    dvTmpF (s*x)+dvTmpF (s*y) < dvTmpF (s*z) := by
  have hzx : z < x := by
    by_contra h
    have hm := dvTmpF_strictAnti.antitoneOn hx hz (le_of_not_gt h)
    have hyf := dvTmpF_pos y hy
    linarith
  have hzy : z < y := by
    by_contra h
    have hm := dvTmpF_strictAnti.antitoneOn hy hz (le_of_not_gt h)
    have hxf := dvTmpF_pos x hx
    linarith
  have hx' := dvTmp_ratio_final s z x hs hz hzx
  have hy' := dvTmp_ratio_final s z y hs hz hzy
  have hx'' := (div_lt_div_iff₀ (dvTmpF_pos x hx) (dvTmpF_pos z hz)).mp hx'
  have hy'' := (div_lt_div_iff₀ (dvTmpF_pos y hy) (dvTmpF_pos z hz)).mp hy'
  have hsum' := add_lt_add hx'' hy''
  have heq := congrArg (fun t : ℝ => dvTmpF (s*z)*t) hsum
  by_contra h
  have hdiff := mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (dvTmpF_pos z hz).le
  nlinarith only [hsum', heq, hdiff]

end DvSpSchmidtLossWork

theorem dv_sp_schmidt_loss_scaled_add_strict (s x y z : ℝ) (hs : 1 < s) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hsum : (fun t : ℝ => -Real.log ((1+Real.sqrt (1-Real.exp (-2*t)))/2)) z = (fun t : ℝ => -Real.log ((1+Real.sqrt (1-Real.exp (-2*t)))/2)) x + (fun t : ℝ => -Real.log ((1+Real.sqrt (1-Real.exp (-2*t)))/2)) y) : (fun t : ℝ => -Real.log ((1+Real.sqrt (1-Real.exp (-2*t)))/2)) (s*x) + (fun t : ℝ => -Real.log ((1+Real.sqrt (1-Real.exp (-2*t)))/2)) (s*y) < (fun t : ℝ => -Real.log ((1+Real.sqrt (1-Real.exp (-2*t)))/2)) (s*z) := by
  exact DvSpSchmidtLossWork.dvTmp_scaled_add s x y z hs hx hy hz hsum
