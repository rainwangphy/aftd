import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040ZonalZeroMean
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm

/-!
# op4040_fixed_cutoff_optimum

Topic: combinatorics   Node: 63f2b307aad6

Provenance: helper lemma. OP-4040, IN-2560. Optimization approach to the signed coefficients in the ordinary spherical design bound of arXiv:2612.00830, for the distance potential question in arXiv:2612.17520. See op4040_nonnegative_low_envelope.

For d≥2 and natural p,m, among the nonnegative spherical zonal polynomials of mean one through degree m with nonpositive coefficients above p there is one maximizing the value at one.
-/

set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
open Finset
namespace ZonalShift
lemma allClosed {X : Type} {I : Sort*} [TopologicalSpace X] {P : X → I → Prop}
    (hc : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} := by
  simp only [Set.setOf_forall]
  exact isClosed_iInter hc

noncomputable def vec (m : ℕ) (u : Fin (m+1) → ℝ) (k : ℕ) :=
  if h : k ≤ m then u ⟨k,Nat.lt_succ_of_le h⟩ else 0
lemma coord (m : ℕ) (k : ℕ) : Continuous (fun u => vec m u k) := by
  by_cases h : k ≤ m
  · simp only [vec,dif_pos h]
    exact continuous_apply _
  simp only [vec,dif_neg h]
  exact continuous_const

lemma evalCont (d m : ℕ) (z : ℝ) :
    Continuous (fun u => spherical_zonal_series d m (vec m u) z) := by
  simp only [spherical_zonal_series_eq_sum_term]
  exact continuous_finsetSum _ fun k _ => (coord m k).mul continuous_const

lemma scaleVec (d m : ℕ) (g : ℕ → ℝ) (r z : ℝ) :
    spherical_zonal_series d m (fun k => r*g k) z = r * spherical_zonal_series d m g z := by
  simp only [spherical_zonal_series_eq_sum_term,mul_sum,mul_assoc]
end ZonalShift

open ZonalShift in
theorem op4040_fixed_cutoff_optimum (d p m : ℕ) (hd : 2 ≤ d) :
    ∃ f : ℕ → ℝ, f 0=1 ∧ (∀ k : ℕ, p < k → k ≤ m → f k ≤ 0) ∧
      (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z) ∧
      ∀ g : ℕ → ℝ, g 0 = 1 → (∀ k : ℕ, p < k → k ≤ m → g k ≤ 0) →
        (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m g z) →
        spherical_zonal_series d m g 1 ≤ spherical_zonal_series d m f 1 := by
  let S := {u : Fin (m+1) → ℝ | u ∈ Metric.sphere 0 1 ∧ 0 ≤ vec m u 0 ∧
    (∀ k : ℕ, p < k → k ≤ m → vec m u k ≤ 0) ∧
    (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m (vec m u) z)}
  let R := fun u => spherical_zonal_series d m (vec m u) 1 / vec m u 0
  have rep (g : ℕ → ℝ) (g0 : g 0=1) (gt : ∀ k : ℕ, p < k → k ≤ m → g k ≤ 0)
      (gF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m g z) :
      ∃ u ∈ S, R u = spherical_zonal_series d m g 1 := by
    let v := fun k : Fin (m+1) => g k
    have v0 : v≠0 := by
      intro e
      have t : g 0=0 := congrFun e 0
      linarith
    let r := ‖v‖⁻¹
    have pr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr v0)
    let u := r • v
    have c (k : ℕ) (hk : k ≤ m) : vec m u k = r*g k := by
      simp only [u,v,vec,dif_pos hk,Pi.smul_apply,smul_eq_mul]
    have h0 : vec m u 0=r := by rw [c 0 (by omega),g0,mul_one]
    have val (z : ℝ) : spherical_zonal_series d m (vec m u) z = r*spherical_zonal_series d m g z := by
      rw [spherical_zonal_series_eq_sum_term,spherical_zonal_series_eq_sum_term,mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [c k (Nat.le_of_lt_succ (mem_range.mp hk)),mul_assoc]
    refine ⟨u,⟨?_,pr.le.trans h0.ge,?_,fun z hz => by rw [val];exact mul_nonneg pr.le (gF z hz)⟩,?_⟩
    · rw [Metric.mem_sphere,dist_zero_right]
      unfold u
      rw [norm_smul,Real.norm_of_nonneg pr.le]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr v0)
    · intro k pk km
      rw [c k km]
      exact mul_nonpos_of_nonneg_of_nonpos pr.le (gt k pk km)
    unfold R
    rw [h0,val]
    field_simp
  have pos (u) (hu : u ∈ S) : 0 < vec m u 0 := by
    exact hu.2.1.lt_of_ne fun e => by
      have h := op4040_zonal_zero_mean d m hd _ e.symm hu.2.2.2
      have uz : u=0 := by
        ext k
        have hk := Nat.le_of_lt_succ k.isLt
        simpa [vec,hk] using h k hk
      have t := hu.1
      simp [uz,Metric.mem_sphere] at t
  have compact : IsCompact S := by
    refine (isCompact_sphere (0 : Fin (m+1) → ℝ) 1).inter_right ?_
    refine IsClosed.inter (isClosed_le continuous_const (coord m 0)) (IsClosed.inter ?_ ?_)
    · refine allClosed fun k => allClosed fun _ => allClosed fun _ => ?_
      exact isClosed_le (coord m k) continuous_const
    refine allClosed fun z => allClosed fun _ => ?_
    exact isClosed_le continuous_const (evalCont d m z)
  have ne : S.Nonempty := by
    obtain ⟨u,h,_⟩ := rep (fun k => if k=0 then 1 else 0) (by simp)
      (fun k hk _ => by simp [show k≠0 by omega]) (by
        intro z hz
        simp [spherical_zonal_series_eq_sum_term,ite_mul,(spherical_zonal_term_one d 0 hd).2])
    exact ⟨u,h⟩
  obtain ⟨u,hu,hr⟩ := compact.exists_isMaxOn ne
    (show ContinuousOn R S from (evalCont d m 1).continuousOn.div
      (coord m 0).continuousOn (fun v hv => (pos v hv).ne'))
  have pu := pos u hu
  refine ⟨fun k => (vec m u 0)⁻¹*vec m u k,inv_mul_cancel₀ pu.ne',
    fun k pk km => mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr pu).le (hu.2.2.1 k pk km),
    fun z hz => ?_,?_⟩
  · rw [scaleVec]
    exact mul_nonneg (inv_pos.mpr pu).le (hu.2.2.2 z hz)
  intro g g0 gt gf
  obtain ⟨v,hv,he⟩ := rep g g0 gt gf
  rw [scaleVec,←he,mul_comm,←div_eq_mul_inv]
  exact hr hv
