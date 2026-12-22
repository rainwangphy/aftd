import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial

/-!
# op4040_zonal_variation

Topic: combinatorics   Node: 9188d6f133da

Provenance: helper lemma. OP-4040, IN-2560. Optimization approach to the signed coefficients in the ordinary spherical design bound of arXiv:2612.00830, for the distance potential question in arXiv:2612.17520. See op4040_nonnegative_low_envelope.

Fix a nonnegative zonal polynomial F in dimension at least two maximizing the value at one under mean one and nonpositive tail above p at fixed cutoff m. If H of the same cutoff vanishes at one, is nonnegative on all zeros of F in the interval and has nonpositive coefficients at every zero tail coefficient of F, the constant coefficient of H is nonnegative.
-/

open Finset
set_option maxHeartbeats 1600000
namespace ZonalShift
lemma cont (d m : ℕ) (f : ℕ → ℝ) : Continuous (spherical_zonal_series d m f) := by
  change Continuous (fun z => ∑ k ∈ range (m+1), f k * spherical_zonal_term d k z)
  refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
  unfold spherical_zonal_term
  exact ((Polynomial.continuous _).comp (show Continuous (fun z : ℝ => (1+z)/2) by fun_prop)).div_const _

lemma dominate (F H : ℝ → ℝ) (cf : Continuous F) (ch : Continuous H)
    (hf : ∀ z, |z| ≤ 1 → 0 ≤ F z) (hz : ∀ z, |z| ≤ 1 → F z=0 → 0 < H z) :
    ∃ b : ℝ, ∀ r ≥ b, ∀ z, |z| ≤ 1 → 0 ≤ r*F z+H z := by
  let T := Set.Icc (-1:ℝ) 1 ∩ {z | H z ≤ 0}
  by_cases ht : T.Nonempty
  · have hT : IsCompact T := isCompact_Icc.inter_right (isClosed_le ch continuous_const)
    have pos : ∀ z ∈ T, 0 < F z := by
      intro z h
      exact (hf z (abs_le.mpr h.1)).lt_of_ne (fun e => (hz z (abs_le.mpr h.1) e.symm).not_ge h.2)
    obtain ⟨t,ht,hm⟩ := hT.exists_isMaxOn ht
      (show ContinuousOn (fun z => -H z/F z) T from ch.neg.continuousOn.div cf.continuousOn
        (fun z h => (pos z h).ne'))
    refine ⟨max 0 (-H t/F t),fun r hr z h => ?_⟩
    rcases le_total (H z) 0 with l|l
    · have h' : z ∈ T := ⟨abs_le.mp h,l⟩
      have u := (div_le_iff₀ (pos z h')).mp ((hm h').trans ((le_max_right _ _).trans hr))
      linarith
    exact add_nonneg (mul_nonneg ((le_max_left _ _).trans hr) (hf z h)) l
  refine ⟨0,fun r hr z h => add_nonneg (mul_nonneg hr (hf z h)) ?_⟩
  exact le_of_not_ge (fun e => ht ⟨z,abs_le.mp h,e⟩)

lemma liftSeries (d m : ℕ) (hd : 2 ≤ d) (f h : ℕ → ℝ) (b a c z : ℝ) :
    spherical_zonal_series d m (fun k => (b*f k + h k + if k=0 then a else 0)/c) z =
      (b*spherical_zonal_series d m f z + spherical_zonal_series d m h z + a)/c := by
  simp only [spherical_zonal_series_eq_sum_term,div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,←sum_mul]
  simp only [add_mul,sum_add_distrib,ite_mul,zero_mul,mul_assoc,←mul_sum]
  simp [(spherical_zonal_term_one d 0 hd).2]

end ZonalShift

theorem op4040_zonal_variation (d p m : ℕ) (hd : 2 ≤ d) (f : ℕ → ℝ) (hf : f 0 = 1)
    (ht : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (best : ∀ g : ℕ → ℝ, g 0 = 1 → (∀ k : ℕ, p < k → k ≤ m → g k ≤ 0) →
      (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m g z) →
      spherical_zonal_series d m g 1 ≤ spherical_zonal_series d m f 1)
    (h : ℕ → ℝ) (hh : ∀ k : ℕ, p < k → k ≤ m → f k = 0 → h k ≤ 0)
    (e : spherical_zonal_series d m h 1 = 0)
    (hz : ∀ z : ℝ, |z| ≤ 1 → spherical_zonal_series d m f z = 0 →
      0 ≤ spherical_zonal_series d m h z) : 0 ≤ h 0 := by
  by_contra! neg
  let a := -(h 0)/2
  have pa : 0 < a := by unfold a; linarith
  obtain ⟨b,hb⟩ := ZonalShift.dominate _ _ (ZonalShift.cont d m f)
    ((ZonalShift.cont d m h).add (continuous_const (y:=a))) hF
    (fun z hp he => add_pos_of_nonneg_of_pos (hz z hp he) pa)
  let t := fun k => max 0 (h k / (-f k))
  let r := max b (a+1+∑ k ∈ range (m+1), t k)
  have low : a+1+(∑ k ∈ range (m+1), t k) ≤ r := le_max_right _ _
  have pos : 0 < r-a := by
    linarith [sum_nonneg (s:=range (m+1)) (fun k _ => show 0 ≤ t k from le_max_left _ _)]
  let g (k : ℕ) := (r*f k+h k+if k=0 then a else 0)/(r-a)
  have z : g 0 = 1 := by
    simp only [g,hf,if_true,mul_one]
    rw [div_eq_iff pos.ne']
    unfold a
    ring
  have tail (k : ℕ) (pk : p < k) (km : k ≤ m) : g k ≤ 0 := by
    simp only [g,if_neg (show k≠0 by omega),add_zero]
    apply div_nonpos_of_nonpos_of_nonneg _ pos.le
    rcases (ht k pk km).eq_or_lt with eq|lt
    · simpa only [eq,mul_zero,zero_add] using hh k pk km eq
    have le : t k ≤ ∑ j ∈ range (m+1), t j :=
      single_le_sum (f:=t) (fun j _ => le_max_left _ _) (mem_range.mpr (by omega))
    have u : h k / (-f k) ≤ r := (le_max_right _ _).trans (by change t k ≤ r; linarith)
    linarith [(div_le_iff₀ (neg_pos.mpr lt)).mp u]
  have good (x : ℝ) (hx : |x| ≤ 1) : 0 ≤ spherical_zonal_series d m g x := by
    unfold g
    rw [ZonalShift.liftSeries _ _ hd,add_assoc]
    exact div_nonneg (hb r (le_max_left _ _) x hx) pos.le
  have c := best g z tail good
  unfold g at c
  rw [ZonalShift.liftSeries _ _ hd,e,div_le_iff₀ pos] at c
  nlinarith [hF 1 (by simp)]
