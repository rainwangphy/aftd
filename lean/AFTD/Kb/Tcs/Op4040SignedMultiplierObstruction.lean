import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op3583RadialRec
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.Op4040ReflectedShiftObstruction
import AFTD.Kb.Tcs.Op4040ZonalLowering
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm

/-!
# op4040_signed_multiplier_obstruction

Topic: combinatorics   Node: 58d42f73940a

Provenance: helper lemma. OP-4040, IN-2827. Signed low coefficients in IN-2560. This refutes two proposed positivity constructions, with no claim about optimizers or the additional objective threshold in the numerical search. For the unequal-radius extension of arXiv:2612.17520. Experiments 73427, 73428, 80152, 80160.

For d=500 and p=4 there is a nonnegative quartic with positive constant zonal coefficient whose value at −1/3 becomes negative under each of two proposed multipliers. The first uses base 1001/1000 with exponents 4(4−k) on nonnegative coefficients and (4−k)² on negative ones. The second uses radii 200 and 210 with the mixed radial midpoint, the physical constant cost, and symmetrized ratios for the negative low coefficients.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
open Finset

namespace SignedRadial

noncomputable def quarticCoef : ℕ → ℝ
  | 0 => 83341/753000
  | 1 => 986/2259
  | 2 => -26447/126000
  | 3 => -998/753
  | _ => 83333/84336

lemma first (t : ℝ) :
    spherical_zonal_term 500 0 t = 1 ∧ spherical_zonal_term 500 1 t = t ∧
    spherical_zonal_term 500 2 t = (500*t^2-1)/499 ∧
    spherical_zonal_term 500 3 t = (502*t^3-3*t)/499 ∧
    spherical_zonal_term 500 4 t = (504*502*t^4-3012*t^2+3)/(501*499) := by
  obtain ⟨a,b,d⟩ := ZonalShift.firstThree 500 (by decide) t
  have e := (op4040_zonal_lowering 500 (by decide) 3 t).2
  norm_num at b d e
  refine ⟨congrFun (spherical_zonal_term_one 500 0 (by decide)).2 t,a,
    by linarith only [b],by linarith only [d],?_⟩
  linarith only [e,congrArg (t * ·) d,b]

lemma G (t : ℝ) : op3583_radial_term 500 4 3 t = t^3 + 3*t/502 ∧
    op3583_radial_term 500 4 2 t = t^2 + 1/504 ∧
    op3583_radial_term 500 4 1 t = t := by
  have recStep (k : ℕ) (b t : ℝ) : op3583_radial_rec (k+1) b t =
      ((b*t*(op3583_radial_rec k (b-2) t).1 - (t^2-1)*(op3583_radial_rec k (b-2) t).2) / (b-k),
        ((k:ℝ)+1)*(op3583_radial_rec k (b-2) t).1) := rfl
  have recZero (b t : ℝ) : op3583_radial_rec 0 b t = (1,0) := rfl
  norm_num [op3583_radial_term,recStep,recZero]
  all_goals repeat' first | constructor | ring1

end SignedRadial
open SignedRadial

theorem op4040_signed_multiplier_obstruction :
    let r : ℝ := 200
    let s : ℝ := 210
    let X := (r+1/r)/2
    let Y := (s+1/s)/2
    let D (u : ℝ) := (u^2-1)*u^6
    let G (k : ℕ) := op3583_radial_term 500 4 (4-k)
    ∃ (f : ℕ → ℝ) (M : ℝ), 0 < f 0 ∧
      (∀ t : ℝ, |t| ≤ 1 → 0 ≤ spherical_zonal_series 500 4 f t) ∧
      X < M ∧ M < Y ∧ D M = 2*D X*D Y/(D X+D Y) ∧
      (∑ k ∈ range 5, f k * spherical_zonal_term 500 k (-1/3) *
        (1001/1000 : ℝ)^(if f k < 0 then (4-k)^2 else 4*(4-k))) < 0 ∧
      (∑ k ∈ range 5, f k * spherical_zonal_term 500 k (-1/3) *
        (if k=0 then ((s/r)^4+(r/s)^4)/2 else if k=4 then 1
        else if f k < 0 then (G k X/G k Y+G k Y/G k X)/2
        else G k X*G k Y/(G k M)^2)) < 0 := by
  intro r s X Y D G
  let C : ℝ := 10223/100
  let A := 2*D X*D Y/(D X+D Y)
  have lo : D X < A := by norm_num [A,D,X,Y,r,s]
  have hi : A < D C := by norm_num [A,D,C,X,Y,r,s]
  obtain ⟨M,hm,h⟩ := intermediate_value_Icc (show X ≤ C by norm_num [X,r,C])
    (show ContinuousOn D (Set.Icc X C) by unfold D; fun_prop)
    (show A ∈ Set.Icc (D X) (D C) from ⟨lo.le,hi.le⟩)
  have xm := lt_of_le_of_ne hm.1 (fun he => lo.ne ((congrArg D he).trans h))
  have mc : M ≤ C := hm.2
  refine ⟨quarticCoef,M,by norm_num [quarticCoef],?_,xm,lt_of_le_of_lt mc (by norm_num [C,Y,s]),h,?_,?_⟩
  · intro t _
    obtain ⟨h0,h1,h2,h3,h4⟩ := first t
    rw [show spherical_zonal_series 500 4 quarticCoef t = (t+1/3)^2*(t-1)^2 by
      norm_num [spherical_zonal_series_eq_sum_term,sum_range_succ,quarticCoef,h0,h1,h2,h3,h4]
      ring]
    positivity
  · obtain ⟨h0,h1,h2,h3,h4⟩ := first (-(1/3))
    norm_num [sum_range_succ,quarticCoef,h0,h1,h2,h3,h4]
  · obtain ⟨h0,h1,h2,h3,h4⟩ := first (-(1/3))
    have mp : 0 < M := lt_trans (by norm_num [X,r]) xm
    have H : 1 / (C^3 + 3*C/502)^2 ≤ 1 / (M^3 + 3*M/502)^2 := by gcongr
    norm_num [sum_range_succ,quarticCoef,h0,h1,h2,h3,h4,G,(fun w => (SignedRadial.G w).1),
      (fun w => (SignedRadial.G w).2.1),
      (fun w => (SignedRadial.G w).2.2)]
    norm_num [C,X,Y,r,s] at H ⊢
    simp only [div_eq_mul_inv] at H ⊢
    linarith only [H]
