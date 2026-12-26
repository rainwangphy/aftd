import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.Op4040OddOrderLift
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.Op4040OptimizerLowBand
import AFTD.Kb.Tcs.Op4040ZonalLowering
import AFTD.Kb.Tcs.SphericalDesignLpSecondLower

/-!
# spherical_design_lp_fourth_sign

Topic: combinatorics   Node: 21bc6977d229

Provenance: original. Related work: OP-4040, IN-2720. Ordinary spherical design linear program as in arXiv:2612.00830, for the unrestricted radial question extending arXiv:2612.17520. See the spherical case of the conjecture before (16) in https://doi.org/10.22405/2226-8383-2024-25-4-53-73.

For natural numbers d, p and m with d ≥ 2, p ≥ 4 and m ≥ p, let f be a sequence of real coefficients with f(0) = 1 and f(k) ≤ 0 for every p < k ≤ m. Assume the normalized zonal expansion F through degree m in dimension d is nonnegative on the closed interval [−1,1]. Assume F(1) is the greatest element (IsGreatest, including membership) of spherical_design_lp_values d p, the design LP objective values over all finite cutoffs. Let a be a real number. Assume 3 ≤ (d+4)a, 0 ≤ (d+2)(d+4)a²−6(d+2)a+3 and (da−1)(p+d−1)(p+d+2) ≤ (d−1)(p−1)(p+2). Then f(4) ≥ 0.
-/

open Finset ZonalShift DesignMass
namespace DesignFourth
set_option maxHeartbeats 2000000
set_option maxRecDepth 4400

lemma evals (d : ℕ) (hd : 2 ≤ d) (z : ℝ) :
    ((d:ℝ)-1)*spherical_zonal_term d 2 z = d*z^2-1 ∧
    ((d:ℝ)-1)*(d+1)*spherical_zonal_term d 4 z =
       (d+2)*((d:ℝ)+4)*z^4-6*(d+2)*z^2+3 := by
  have e := mulZ d 0 hd z
  simp [up,(spherical_zonal_term_one d 0 hd).2] at e
  have a := (op4040_zonal_lowering d hd 1 z).2
  have b := (op4040_zonal_lowering d hd 2 z).2
  have c := (op4040_zonal_lowering d hd 3 z).2
  norm_num [(spherical_zonal_term_one d 0 hd).2,←e] at a b c
  have t : ((d:ℝ)-1)*spherical_zonal_term d 2 z=d*z^2-1 := by linear_combination a
  refine ⟨t,?_⟩
  have u : ((d:ℝ)-1)*d*spherical_zonal_term d 3 z=d*(d+2)*z^3-3*d*z := by
    linear_combination ((d:ℝ)-1)*b + ((d:ℝ)+2)*z*t
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
  apply mul_left_cancel₀ dp.ne'
  linear_combination (d:ℝ)*((d:ℝ)-1)*c + ((d:ℝ)+4)*z*u - 3*(d:ℝ)*t

lemma second (d : ℕ) (hd : 2 ≤ d) :
    ((d:ℝ)-1)*(d+2)*DesignMass.scale d 2=2 := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have dr : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h := DesignMass.step d 1 hd
  rw [DesignMass.first d hd] at h
  norm_num [up] at h
  rw [show 4+(d:ℝ)-2=d+2 by ring] at h
  field_simp at h
  linarith only [h]

lemma tangent (d m : ℕ) (hd : 2 ≤ d) (hm : 4 ≤ m) (f : ℕ → ℝ) (hf : f 0=1)
    (hF : ∀ z, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (a : ℝ) (h : 3 ≤ ((d:ℝ)+4)*a)
    (ha : 0 ≤ ((d:ℝ)+2)*(d+4)*a^2-6*(d+2)*a+3)
    (hb : d*a ≤ 1 + ((d:ℝ)-1)*(DesignMass.scale d 2*f 2)) :
    0 ≤ f 4 := by
  let g (k : ℕ) := if k ≤ m then f k else 0
  let F := spherical_zonal_series d m f
  have e : spherical_zonal_series d m g = F := funext (DesignMass.extend d m m le_rfl f)
  have mom (k : ℕ) (hk : k ≤ m) :
      Rep d (fun z => spherical_zonal_term d k z * F z) (DesignMass.scale d k * f k) := by
    have q := DesignMass.product d k hd m g (fun i hi => if_neg (by omega))
    rwa [e,show g k=f k from if_pos hk] at q
  have f0 : Rep d F 1 := ⟨m,f,hf,fun _ => rfl⟩
  let D := ((d:ℝ)-1)*(d+1)
  let C := (2*((d:ℝ)+2))*((d+4)*a-3)
  have dr : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have ok : 0 ≤ C := mul_nonneg (by positivity) (sub_nonneg.mpr h)
  have nr := DesignMass.add d (mom 2 (by omega)) f0 ((d:ℝ)-1) (1-d*a)
  have pos := DesignMass.positive d hd
    (DesignMass.add d (mom 4 hm) nr ((d:ℝ)*D) (-C)) (by
      intro z hz
      have nn : 0 ≤ (d:ℝ)*( ((d:ℝ)+2)*(d+4)*a^2-6*(d+2)*a+3+
          (d+2)*(d+4)*(z^2-a)^2)*F z :=
        mul_nonneg (mul_nonneg (by positivity) (add_nonneg ha (by positivity))) (hF z hz)
      apply nn.trans
      apply le_of_eq
      obtain ⟨two,four⟩ := evals d hd z
      unfold D C
      linear_combination - (d:ℝ)*F z * four + (2*((d:ℝ)+2))*((d+4)*a-3)*F z*two)
  have v : 0 ≤ ((d:ℝ)-1)*(DesignMass.scale d 2*f 2)+(1-d*a)*1 := by linarith only [hb]
  have pd : 0 < (d:ℝ)*D := by unfold D;exact mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
  apply nonneg_of_mul_nonneg_right _ (DesignMass.positiveScale d hd 4)
  apply nonneg_of_mul_nonneg_right _ pd
  linarith only [pos,mul_nonneg ok v]
end DesignFourth

set_option maxHeartbeats 2000000

theorem spherical_design_lp_fourth_sign (d p m : ℕ) (hd : 2 ≤ d) (hp : 4 ≤ p)
    (hm : p ≤ m) (f : ℕ → ℝ) (hf : f 0=1)
    (ht : ∀ j, p < j → j ≤ m → f j ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (best : IsGreatest (spherical_design_lp_values d p) (spherical_zonal_series d m f 1))
    (a : ℝ) (hs : 3 ≤ ((d:ℝ)+4)*a)
    (ha : 0 ≤ ((d:ℝ)+2)*(d+4)*a^2-6*(d+2)*a+3)
    (hu : (d*a-1)*((p:ℝ)+d-1)*(p+d+2) ≤ (d-1)*(p-1)*(p+2)) : 0 ≤ f 4 := by
  have lo := spherical_design_lp_second_lower d p m hd (by omega) hm f hf ht hF best
  apply DesignFourth.tangent d m hd (by omega) f hf hF a hs ha
  have dr : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have pr : 4 ≤ (p:ℝ) := by exact_mod_cast hp
  have den : 0 < ((p:ℝ)+d-1)*(p+d+2) := mul_pos (by linarith) (by linarith)
  have ss := DesignFourth.second d hd
  apply le_of_mul_le_mul_right _ (mul_pos den (show 0 < (d:ℝ)+2 by positivity))
  linear_combination lo + ((d:ℝ)+2)*hu - ((p:ℝ)+d-1)*(p+d+2)*f 2*ss
