import AFTD.Prelude
import AFTD.Kb.Tcs.Op3950TransportGain
import AFTD.Kb.Tcs.Op3583PositiveTransport
import AFTD.Kb.Tcs.Op3583VolterraRadial
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.Op3583ExpansionCoefficient
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op3583VolterraNegative
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.Op3583AngularAction

/-!
# op3950_zonal_transport

Topic: combinatorics   Node: 4c900f393ecd

Provenance: helper lemma. For OP-3950, the two-polynomial bound motivated by arXiv:2612.17520 §4.4 and arXiv:2612.00830 §2. Uses the all-order radial transport and quadratic form estimates of OP-3583.

Given an OP-3583 angular basis through p≥2 and proportional normalized zonal modes in dimension d≥2, let Q have positive constant coefficient q₀ and be nonnegative on [−1,1]. Then q₀ cosh(s−t) plus the sum over j<p of q_{p−j} Z_{p−j}(z) times the symmetric Volterra increment of the jth radial function is at least q₀ for all s,t≥0 and |z|≤1.
-/

open Finset
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
namespace DualSweep

lemma series (d p : ℕ) (hd : 2 ≤ d) (q : ℕ → ℝ) (z : ℝ) :
    spherical_zonal_series d p q z =
    q 0 + ∑ j ∈ range p, q (p-j)*spherical_zonal_term d (p-j) z := by
  rw [spherical_zonal_series_eq_sum_term,sum_range_succ',add_comm,
    (spherical_zonal_term_one d 0 hd).2,mul_one]
  congr 1
  rw [←sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  rw [show p-1-j+1 = p-j by have := mem_range.mp hj; omega]

end DualSweep

open Finset in
theorem op3950_zonal_transport (d p : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p)
    (H : ℕ → ℝ → ℝ) (h0 : H 0 = fun _ => 1)
    (hact : ∀ m ≤ p, ∀ z A, op3583_angular_action d z A →
      A (H m) = (m:ℝ)*(m+(d:ℝ)-2)*H m z)
    (hexp : ∀ m ≤ p, ∀ t ≥ 1, ∀ u : ℝ, (t-u)^m =
      ∑ j ∈ range (m+1), op3583_expansion_coefficient d m j t * H (m-j) u)
    (b : ℕ → ℝ) (hb : ∀ k ≤ p, ∀ z, spherical_zonal_term d k z = b k * H k z)
    (q : ℕ → ℝ) (hq : 0 < q 0)
    (hQ : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d p q z)
    (z : ℝ) (hz : |z| ≤ 1) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let G := fun j (u : ℝ) => op3583_radial_term d p j (Real.exp (u/p))
    q 0 ≤ q 0 * PowerSweep.base s t + ∑ j ∈ range p,
      q (p-j)*spherical_zonal_term d (p-j) z*PowerSweep.ker (PowerSweep.inc (G j)) s t := by
  intro G
  let B := fun j => q (p-j)*b (p-j)/q 0
  have id (j : ℕ) (y : ℝ) : q 0 * (B j * H (p-j) y) =
      q (p-j)*spherical_zonal_term d (p-j) y := by
    rw [hb _ (Nat.sub_le _ _)]
    unfold B
    field_simp
  have seed (y : ℝ) (hy : |y| ≤ 1) : 0 ≤ 1 + ∑ j ∈ range p, B j * H (p-j) y := by
    apply nonneg_of_mul_nonneg_right _ hq
    rw [mul_add,mul_one,mul_sum]
    simp_rw [id]
    rw [←DualSweep.series _ _ hd]
    exact hQ y hy
  have tr := op3583_positive_transport d p hd hp H h0 hact hexp B seed z hz
  have e : PowerSweep.base s t = PowerSweep.base (min s t) (max s t) := by
    rcases le_total s t with h|h
    · rw [min_eq_left h,max_eq_right h]
    rw [min_eq_right h,max_eq_left h,PowerSweep.base,PowerSweep.base,add_comm]
  rw [e]
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  refine op3950_transport_gain p G (fun j _ => PowerSweep.radialContinuous _ _ _)
    (fun j hj => (op3583_volterra_radial d hd' p j hj).choose_spec.pg)
    (q 0) (fun j => q (p-j)*spherical_zonal_term d (p-j) z)
    (min s t) (max s t) (le_min hs ht) min_le_max ?_
  intro x hx xt
  have h := mul_nonneg hq.le (tr x _ ((le_min hs ht).trans hx) xt)
  rw [mul_add,mul_sum] at h
  simp_rw [←mul_assoc (q 0) (_ * H _ _),id] at h
  exact h
