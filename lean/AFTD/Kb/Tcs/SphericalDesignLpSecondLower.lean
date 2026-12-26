import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.Op4040OddOrderLift
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.Op4040OptimizerLowBand
import AFTD.Kb.Tcs.Op4040ZonalLowering
import AFTD.Kb.Tcs.Op4040FirstTwoSigns
import AFTD.Kb.Tcs.Op4040ZonalVariation
import AFTD.Kb.Tcs.Op4040DecayingAngularTransport
import AFTD.Kb.Tcs.SphericalDesignLpUpperCoefficients

/-!
# spherical_design_lp_second_lower

Topic: combinatorics   Node: 66e39f22096a

Provenance: original. Related work: OP-4040, IN-2720. Ordinary spherical design linear program as in arXiv:2612.00830, for the unrestricted radial question extending arXiv:2612.17520. See the spherical case of the conjecture before (16) in https://doi.org/10.22405/2226-8383-2024-25-4-53-73.

For natural numbers d, p and m with d ≥ 2, p ≥ 2 and m ≥ p, let f be a sequence of real coefficients with f(0) = 1 and f(k) ≤ 0 for every p < k ≤ m. Assume the normalized zonal expansion F through degree m in dimension d is nonnegative on the closed interval [−1,1]. Assume F(1) is the greatest element (IsGreatest, including membership) of spherical_design_lp_values d p, the design LP objective values over all finite cutoffs. Then (d−1)(d+2)(p−1)(p+2) ≤ 2(p+d−1)(p+d+2) f(2).
-/

open Finset ZonalShift DesignBorder
namespace DesignSecond
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

lemma test (d p m : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p) (hm : p ≤ m)
    (f : ℕ → ℝ) (hf : f 0=1) (ht : ∀ k, p < k → f k ≤ 0)
    (cut : ∀ k, m < k → f k=0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d (m+2) f z)
    (best : IsGreatest (spherical_design_lp_values d p) (spherical_zonal_series d (m+2) f 1))
    (top : 0 ≤ f p) (skip : f (p+1)=0) :
    ((d:ℝ)-1)*(d+2)*(p-1)*(p+2) ≤ 2*((p:ℝ)+d-1)*(p+d+2)*f 2 := by
  have dr : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have pr : 2 ≤ (p:ℝ) := by exact_mod_cast hp
  let P := ((p:ℝ)-1)*(p+2)
  let T := 2*(p:ℝ)+d-1
  have tp : 0 < T := by unfold T;linarith
  let R (k : ℕ) := ((k:ℝ)-p+1)*(k-p-2)
  let a (k : ℕ) := f k*R k
  let b := sh d 0 a
  let c := sh d 0 b
  let r := dropRate d
  let v (k : ℕ) := (if k+2 ≤ m+2 then f (k+2)*r (k+2) else 0) - f k*r k
  let g (k : ℕ) := c k - a k + T*v k
  have an (k : ℕ) (hk : p-1 ≤ k) : a k ≤ 0 := by
    unfold a R
    rcases (show k+1=p ∨ k=p ∨ k=p+1 ∨ p+2 ≤ k by omega) with h|h|h|h
    · have e : (k:ℝ)+1=p := by exact_mod_cast h
      rw [show (k:ℝ)-p+1=0 by linarith,zero_mul,mul_zero]
    · subst k
      exact mul_nonpos_of_nonneg_of_nonpos top
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    · rw [h,skip,zero_mul]
    have e : (p:ℝ)+2 ≤ k := by exact_mod_cast h
    exact mul_nonpos_of_nonpos_of_nonneg (ht _ (by omega)) (mul_nonneg (by linarith) (by linarith))
  have bn (k : ℕ) (hk : p ≤ k) : b k ≤ 0 :=
    (DesignBorder.neg d k hd (by omega) 0 le_rfl a (an _ (by omega)) (an _ (by omega))).trans
      (mul_nonpos_of_nonneg_of_nonpos (ups d _ hd).1.le (an _ (by omega)))
  have gn (k : ℕ) (hk : p < k) (_ : k ≤ m+2) (h : f k=0) : g k ≤ 0 := by
    have cn : c k ≤ 0 :=
      (DesignBorder.neg d k hd (by omega) 0 le_rfl b (bn _ (by omega)) (bn _ (by omega))).trans
        (mul_nonpos_of_nonneg_of_nonpos (ups d _ hd).1.le (bn _ (by omega)))
    have vn : v k ≤ 0 := by
      unfold v
      rw [h,zero_mul,sub_zero]
      split
      · exact mul_nonpos_of_nonpos_of_nonneg (ht _ (by omega)) (signRate d _ hd)
      exact le_rfl
    unfold g a
    rw [h,zero_mul,sub_zero]
    exact add_nonpos cn (mul_nonpos_of_nonneg_of_nonpos tp.le vn)
  have ac (j : ℕ) (hj : m < j) : a j=0 := by simp [a,cut j hj]
  have short (j : ℕ) (hj : m+1 < j) : b j=0 := (DesignBorder.raise d m hd 0 a ac).1 j hj
  have cv := (DesignBorder.raise d (m+1) hd 0 b short).2
  have ev (x : ℝ) :
      spherical_zonal_series d (m+2) g x =
      (x^2-1)*(∑ k ∈ range (m+2+1), f k*R k*spherical_zonal_term d k x) +
      T*(∑ k ∈ range (m+2+1), f k*r k*(spherical_zonal_term d (k-2) x-spherical_zonal_term d k x)) := by
    have ax : spherical_zonal_series d (m+2) a x = spherical_zonal_series d m a x := by
      rw [spherical_zonal_series_eq_sum_term,sum_range_succ,sum_range_succ,
        ac (m+2) (by omega),ac (m+1) (by omega),zero_mul,zero_mul,add_zero,add_zero,
        spherical_zonal_series_eq_sum_term]
    have ce : spherical_zonal_series d (m+2) c x = x^2*spherical_zonal_series d (m+2) a x := by
      rw [cv,(DesignBorder.raise d m hd 0 a ac).2,ax]
      ring
    have ve := move d (m+2) 2 hd (by omega) f r
      (by intro k hk;simp [r,dropRate,not_le.mpr hk]) x
    change spherical_zonal_series d (m+2) v x = _ at ve
    have de : spherical_zonal_series d (m+2) g x = spherical_zonal_series d (m+2) c x -
        spherical_zonal_series d (m+2) a x + T*spherical_zonal_series d (m+2) v x := by
      simp only [g,spherical_zonal_series_eq_sum_term,add_mul,sub_mul,mul_assoc,
        sum_add_distrib,sum_sub_distrib,mul_sum]
    rw [de,ce,ve,spherical_zonal_series_eq_sum_term]
    unfold a
    ring
  have endpt : spherical_zonal_series d (m+2) g 1=0 := by
    simp [ev,(spherical_zonal_term_one d _ hd).1]
  have point (x : ℝ) (hx : |x| ≤ 1) (zero : spherical_zonal_series d (m+2) f x=0) :
      0 ≤ spherical_zonal_series d (m+2) g x := by
    have vanish' := ZonalShift.vanish d (m+2) hd f hF x hx zero
    have min' := MixedPropagation.angular d (m+2) hd f x hx (by
      intro y hy
      rw [← spherical_zonal_series_eq_sum_term,← spherical_zonal_series_eq_sum_term,zero]
      exact hF y hy)
    rw [spherical_zonal_series_eq_sum_term] at zero
    rw [ev]
    calc
      0 ≤ (x^2-1)*(P*(∑ k ∈ range (m+2+1),f k*spherical_zonal_term d k x) +
          ∑ k ∈ range (m+2+1),f k*((k:ℝ)*(k+d-2))*spherical_zonal_term d k x) +
          T*x*((∑ k ∈ range (m+2+1),f k*(k:ℝ)*spherical_zonal_term d (k-1) x) -
          x*∑ k ∈ range (m+2+1),f k*(k:ℝ)*spherical_zonal_term d k x) := by
        rw [zero,mul_zero,zero_add,vanish',sub_self,mul_zero,add_zero]
        exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith [(abs_le.mp hx).1,(abs_le.mp hx).2]) min'
      _ = _ := by
        simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
        refine sum_congr rfl fun k _ => ?_
        unfold r R P T
        rw [mul_assoc (f k) (dropRate d k),jump d k hd]
        ring
  have low := op4040_zonal_variation d p (m+2) hd f hf (fun k hk _ => ht k hk) hF
    (fun q q0 qt qF => best.2 ⟨m+2,q,q0,qt,qF,rfl⟩) g gn endpt point
  have u1 : 1-up d 1 = 1/(d:ℝ) := by
    norm_num [up]
    have dp : 0 < (d:ℝ) := by linarith
    field_simp
    ring
  have u2 : 1-up d 2 = 2/((d:ℝ)+2) := by
    norm_num [up]
    rw [show 4+(d:ℝ)-2=d+2 by ring]
    field_simp
    ring
  have dro : dropRate d 2 = 2/(d:ℝ) := by
    norm_num [dropRate]
  have dp : (0:ℝ)<d := by linarith
  norm_num [g,c,b,sh,a,R,T,v,r,u1,u2,show up d 0=1 by simp [up],
    dro,show dropRate d 0=0 by simp [dropRate],hf] at low
  field_simp at low
  linarith only [low]

end DesignSecond

set_option maxHeartbeats 1800000

theorem spherical_design_lp_second_lower (d p m : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p)
    (hm : p ≤ m) (f : ℕ → ℝ) (hf : f 0=1)
    (ht : ∀ j, p < j → j ≤ m → f j ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (best : IsGreatest (spherical_design_lp_values d p) (spherical_zonal_series d m f 1)) :
    ((d:ℝ)-1)*(d+2)*(p-1)*(p+2) ≤ 2*((p:ℝ)+d-1)*(p+d+2)*f 2 := by
  obtain ⟨top,_,skip⟩ := spherical_design_lp_upper_coefficients d p m hd hp hm f hf ht hF best
  let a (i : ℕ) := if i ≤ m then f i else 0
  have ext : spherical_zonal_series d (m+2) a = spherical_zonal_series d m f :=
    funext (DesignMass.extend d m (m+2) (by omega) f)
  rw [show f 2 = a 2 from (if_pos (by omega : 2 ≤ m)).symm]
  apply DesignSecond.test d p m hd hp hm a
  · simp [a,hf]
  · intro k hk
    unfold a
    split
    · exact ht k hk (by assumption)
    exact le_rfl
  · intro k hk
    exact if_neg (by omega)
  · rwa [ext]
  · rwa [ext]
  · simpa [a,hm] using top.le
  · unfold a
    split
    · exact skip (by assumption)
    rfl
