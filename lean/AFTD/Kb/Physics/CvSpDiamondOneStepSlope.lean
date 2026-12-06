import AFTD.Prelude
import AFTD.Kb.Physics.CvSpSidedDerivativeOrder
import AFTD.Kb.Physics.CvParallel

/-!
# cv_sp_diamond_one_step_slope

Topic: quantum_mechanics   Node: b3029f1093e8

Provenance: helper lemma. Same-threshold diamond decoration for OP-3076

If a map fixes the diamond cubic root and has one-sided slopes at least one, putting two copies of the map in series in parallel with a two-link path transforms its left and right slopes by the explicit affine formulas.
-/

open Set
open scoped Topology

namespace CVDiamondStep

theorem denom_eq (r : ℝ) (hc : r^3+r^2=1) : r^2+(1-r^2)^2=r := by
  have h : r^3+r^2-1=0 := by linarith
  linear_combination (r-1)*h

theorem left_coeff (r L : ℝ) (hr : 0<r) (hc : r^3+r^2=1) :
    ((2*r)*((1-r^2)*(1-r^2))+r^2*((2*r)*(1-r^2)+(1-r^2)*(2*r*L))) /
        (r^2+(1-r^2)*(1-r^2))^2 = 2*r^2+2*r^4*L := by
  have hd : r^2+(1-r^2)*(1-r^2)=r := by simpa [pow_two] using denom_eq r hc
  have hs : 1-r^2=r^3 := by linarith
  rw [hd,hs]
  field_simp [hr.ne']
  ring_nf
  nlinarith [hc, congrArg (fun x : ℝ => x * L) hc]

theorem right_coeff (r R : ℝ) (hr : 0<r) (hc : r^3+r^2=1) :
    ((2*r*R)*((1-r^2)*(1-r^2))+r^2*((2*r)*(1-r^2)+(1-r^2)*(2*r*R))) /
        (r^2+(1-r^2)*(1-r^2))^2 = 2*r^4+2*r^2*R := by
  have hd : r^2+(1-r^2)*(1-r^2)=r := by simpa [pow_two] using denom_eq r hc
  have hs : 1-r^2=r^3 := by linarith
  rw [hd,hs]
  field_simp [hr.ne']
  ring_nf
  nlinarith [hc, congrArg (fun x : ℝ => x * R) hc]

end CVDiamondStep
open CVDiamondStep

theorem cv_sp_diamond_one_step_slope (f : ℝ→ℝ) (r L R : ℝ) (hr : 0<r) (hc : r^3+r^2=1)
    (hfix : f r=r) (hL : 1≤L) (hR : 1≤R)
    (hleft : HasDerivWithinAt f L (Iic r) r)
    (hright : HasDerivWithinAt f R (Ici r) r) :
    HasDerivWithinAt (fun x => cv_parallel (x*x) (f x*f x))
        (2*r^2+2*r^4*L) (Iic r) r ∧
    HasDerivWithinAt (fun x => cv_parallel (x*x) (f x*f x))
        (2*r^4+2*r^2*R) (Ici r) r := by
  have hidL : HasDerivWithinAt (fun x : ℝ => x) 1 (Iic r) r := hasDerivWithinAt_id r _
  have hidR : HasDerivWithinAt (fun x : ℝ => x) 1 (Ici r) r := hasDerivWithinAt_id r _
  have htL : HasDerivWithinAt (fun x : ℝ => x*x) (2*r) (Iic r) r := by
    apply (hidL.fun_mul hidL).congr_deriv
    ring
  have htR : HasDerivWithinAt (fun x : ℝ => x*x) (2*r) (Ici r) r := by
    apply (hidR.fun_mul hidR).congr_deriv
    ring
  have hfL : HasDerivWithinAt (fun x => f x*f x) (2*r*L) (Iic r) r := by
    apply (hleft.fun_mul hleft).congr_deriv
    rw [hfix]
    ring
  have hfR : HasDerivWithinAt (fun x => f x*f x) (2*r*R) (Ici r) r := by
    apply (hright.fun_mul hright).congr_deriv
    rw [hfix]
    ring
  have htie : r*r=f r*f r := by rw [hfix]
  have hmL := CVMaxSlope.left_tie (fun x : ℝ => x*x) (fun x => f x*f x) r (2*r) (2*r*L) htie htL hfL
  have hmR := CVMaxSlope.right_tie (fun x : ℝ => x*x) (fun x => f x*f x) r (2*r) (2*r*R) htie htR hfR
  have htwo : 0≤2*r := by positivity
  have hleL : 2*r≤2*r*L := by simpa using mul_le_mul_of_nonneg_left hL htwo
  have hleR : 2*r≤2*r*R := by simpa using mul_le_mul_of_nonneg_left hR htwo
  rw [min_eq_left hleL] at hmL
  rw [max_eq_right hleR] at hmR
  have hd : r*r+(1-r*r)*(1-f r*f r) ≠ 0 := by
    rw [hfix]
    have : r^2+(1-r^2)^2=r := denom_eq r hc
    have : r*r+(1-r*r)*(1-r*r)=r := by simpa [pow_two] using this
    rw [this]
    exact hr.ne'
  have hPL := CVMaxSlope.parallel_deriv (fun x : ℝ => x*x) (fun x => f x*f x)
    (fun x => max (x*x) (f x*f x)) r (2*r) (2*r*L) (2*r) (Iic r) htL hfL hmL (by simpa [htie] using hd)
  have hPR := CVMaxSlope.parallel_deriv (fun x : ℝ => x*x) (fun x => f x*f x)
    (fun x => max (x*x) (f x*f x)) r (2*r) (2*r*R) (2*r*R) (Ici r) htR hfR hmR (by simpa [htie] using hd)
  constructor
  · have heq := left_coeff r L hr hc
    change HasDerivWithinAt (fun x => cv_parallel (x*x) (f x*f x)) _ (Iic r) r at hPL
    apply hPL.congr_deriv
    simpa [hfix,pow_two] using heq
  · have heq := right_coeff r R hr hc
    change HasDerivWithinAt (fun x => cv_parallel (x*x) (f x*f x)) _ (Ici r) r at hPR
    apply hPR.congr_deriv
    simpa [hfix,pow_two] using heq
