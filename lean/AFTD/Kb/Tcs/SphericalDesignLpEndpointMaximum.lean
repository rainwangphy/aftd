import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.Op4040OddOrderLift
import AFTD.Kb.Tcs.SphericalZonalTranslationNonnegative
import AFTD.Kb.Tcs.Op4040ContactQuadrature

/-!
# spherical_design_lp_endpoint_maximum

Topic: combinatorics   Node: 3e64a1812a59

Provenance: original. Related work: OP-4040, IN-2720. Ordinary spherical design linear program as in arXiv:2612.00830, for the unrestricted radial question extending arXiv:2612.17520. See the spherical case of the conjecture before (16) in https://doi.org/10.22405/2226-8383-2024-25-4-53-73.

In dimension d≥3, for any natural strength and cutoff, a nonnegative mean-one zonal polynomial with coefficients nonpositive above the strength that maximizes the value at one at that cutoff takes its maximum on the interval at one.
-/

open Finset
set_option maxHeartbeats 1600000

theorem spherical_design_lp_endpoint_maximum (d p m : ℕ) (hd : 3 ≤ d)
    (f : ℕ → ℝ) (hf : f 0=1)
    (ht : ∀ j, p < j → j ≤ m → f j ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (best : ∀ g : ℕ → ℝ, g 0=1 → (∀ j, p < j → j ≤ m → g j ≤ 0) →
      (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m g z) →
      spherical_zonal_series d m g 1 ≤ spherical_zonal_series d m f 1)
    (x : ℝ) (hx : |x| ≤ 1) :
    spherical_zonal_series d m f x ≤ spherical_zonal_series d m f 1 := by
  classical
  have hd' : 2 ≤ d := by omega
  obtain ⟨ι,s,w,z,hw,h1,hu,top⟩ := op4040_contact_quadrature d p m hd' f hf ht hF best
  let A := ∑ i ∈ s, if z i=1 then w i else 0
  let W := spherical_zonal_series d m f
  let B (y : ℝ) := ∑ k ∈ range (m+1), f k*(spherical_zonal_term d k x*spherical_zonal_term d k y)
  have e : B 1=W x := by simp [B,W,spherical_zonal_series_eq_sum_term,(spherical_zonal_term_one d _ hd').1]
  have avg : (∑ i ∈ s,w i*B (z i))=1 := by
    let U (k) := ∑ i ∈ s,w i*spherical_zonal_term d k (z i)
    calc
      _ = ∑ k ∈ range (m+1), f k*(spherical_zonal_term d k x*U k) := by
        simp only [B,U,mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
      _ = 1 := by
        rw [sum_range_succ']
        have t (k : ℕ) (hk : k ∈ range m) :
            f (k+1)*(spherical_zonal_term d (k+1) x * U (k+1))=0 := by
          by_cases h : f (k+1)=0
          · rw [h,zero_mul]
          have u : U (k+1)=0 := (hu _ (by omega) (by simp only [mem_range] at hk;omega)).2 (.inr h)
          rw [u,mul_zero,mul_zero]
        rw [sum_eq_zero t]
        simp [hf,U,(spherical_zonal_term_one d 0 hd').2,h1]
  have ap : 0 < A := by
    have h : 0 < A*W 1 := top.symm ▸ one_pos
    exact pos_of_mul_pos_left h (hF 1 (by norm_num))
  apply le_of_mul_le_mul_left _ ap
  rw [top,←avg]
  change A * W x ≤ _
  unfold A
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  by_cases l : z i=1
  · simp [l,e]
  rw [if_neg l,zero_mul]
  exact mul_nonneg (hw i hi).1 (spherical_zonal_translation_nonnegative d m hd f hF x (z i)
    hx (hw i hi).2.1)
