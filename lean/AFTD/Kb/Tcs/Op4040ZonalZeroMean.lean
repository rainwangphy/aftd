import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040ZonalLowering
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace

/-!
# op4040_zonal_zero_mean

Topic: combinatorics   Node: 50606c4ec277

Provenance: helper lemma. OP-4040, IN-2560. Optimization approach to the signed coefficients in the ordinary spherical design bound of arXiv:2612.00830, for the distance potential question in arXiv:2612.17520. See op4040_nonnegative_low_envelope.

A nonnegative spherical zonal series of any finite cutoff in dimension at least two with zero constant coefficient has zero coefficients throughout the cutoff.
-/

open Polynomial Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
namespace ZonalShift

lemma noSource (a : ℝ) (ha : 0 < a) (P : ℝ[X])
    (nn : ∀ x ∈ Set.Icc (0:ℝ) 1, (JF.L a a P).eval x ≤ 0) : JF.L a a P = 0 := by
  let V := fun x : ℝ => (x*(1-x))^a * (derivative P).eval x
  have c : Continuous V := ((show Continuous (fun x : ℝ => x*(1-x)) by fun_prop).rpow_const
    (fun _ => Or.inr ha.le)).mul (Polynomial.continuous _)
  have der (x : ℝ) (hx : x ∈ interior (Set.Icc (0:ℝ) 1)) :
      HasDerivAt V ((x*(1-x))^(a-1) * (JF.L a a P).eval x) x := by
    rw [interior_Icc] at hx
    have px := mul_pos hx.1 (sub_pos.mpr hx.2)
    have dv := ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1)).rpow_const
      (p := a) (Or.inl px.ne')
    convert! dv.mul ((derivative P).hasDerivAt x) using 1
    simp only [JF.L,JF.σ,JF.τ,eval_add,eval_sub,eval_one,eval_mul,eval_C,eval_X,
      Pi.mul_apply]
    rw [show (x*(1-x))^a=(x*(1-x))^(a-1)*(x*(1-x)) by
      rw [Real.rpow_sub_one px.ne',div_mul_cancel₀ _ px.ne']]
    ring
  have anti : AntitoneOn V (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) c.continuousOn
      (fun x hx => (der x hx).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(der x hx).deriv]
    have h : x ∈ Set.Icc (0:ℝ) 1 := interior_subset hx
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (mul_nonneg h.1 (sub_nonneg.mpr h.2)) _) (nn x h)
  have h : derivative P = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioo_infinite zero_lt_one).mono
    intro x hx
    have h0 : V 0=0 := by simp [V,Real.zero_rpow ha.ne']
    have h1 : V 1=0 := by simp [V,Real.zero_rpow ha.ne']
    have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.le⟩
    have e : V x=0 := le_antisymm
      ((anti ⟨le_rfl,zero_le_one⟩ hx' hx.1.le).trans h0.le)
      (h1.ge.trans (anti hx' ⟨zero_le_one,le_rfl⟩ hx.2.le))
    change (derivative P).eval x=eval x 0
    rw [eval_zero]
    exact (mul_eq_zero.mp e).resolve_left (Real.rpow_pos_of_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) a).ne'
  simp [JF.L,h]

noncomputable def zoneEigen (d k : ℕ) : ℝ := (k:ℝ)*(k+d-2)
noncomputable def poly (d m : ℕ) (f : ℕ → ℝ) :=
  ∑ k ∈ range (m+1), C (f k) * mode d k

lemma diagonal (d m : ℕ) (hd : 2 ≤ d) (f : ℕ → ℝ) :
    let a := ((d:ℝ)-1)/2
    JF.L a a (poly d m f) = poly d m (fun k => -(zoneEigen d k) * f k) := by
  intro a
  simp only [JF.L,poly,map_sum,derivative_C_mul,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have h : JF.L a a (mode d k) = -C (zoneEigen d k)*mode d k := eig d k hd
  unfold JF.L at h
  rw [map_mul,map_neg]
  linear_combination C (f k)*h

lemma strict (d : ℕ) (hd : 2 ≤ d) : StrictMono (zoneEigen d) := by
  intro i j h
  have e : (i:ℝ)<j := by exact_mod_cast h
  have d' : (2:ℝ) ≤ d := by exact_mod_cast hd
  unfold zoneEigen
  nlinarith [mul_pos (sub_pos.mpr e) (show 0 < (j:ℝ)+i+d-2 by
    linarith [(Nat.cast_nonneg (α:=ℝ) i)])]

lemma independent (d m : ℕ) (hd : 2 ≤ d) (f : ℕ → ℝ) (hz : poly d m f=0) :
    ∀ k ≤ m, f k=0 := by
  induction m generalizing f with
  | zero =>
    intro k hk
    have e := congrArg (fun Q : ℝ[X] => Q.eval 1) hz
    simpa [poly,norm d 0 hd,show k=0 by omega] using e
  | succ m ih =>
    let g (k) := (zoneEigen d (m+1)-zoneEigen d k)*f k
    have r : poly d (m+1) g = C (zoneEigen d (m+1))*poly d (m+1) f +
        poly d (m+1) (fun k => -(zoneEigen d k)*f k) := by
      unfold poly
      rw [mul_sum,←sum_add_distrib]
      refine sum_congr rfl fun k hk => ?_
      simp [g]
      <;> ring
    rw [←diagonal d (m+1) hd f,hz] at r
    have hg : poly d m g=0 := by
      unfold poly at r
      rw [sum_range_succ] at r
      simpa [g,poly,JF.L] using r
    have lo (k) (hk : k ≤ m) : f k=0 :=
      (mul_eq_zero.mp (ih g hg k hk)).resolve_left
        (sub_ne_zero.mpr (strict d hd (Nat.lt_succ_of_le hk)).ne')
    intro k hk
    rcases hk.eq_or_lt with rfl|lt
    · unfold poly at hz
      rw [sum_range_succ,sum_eq_zero (fun i hi => by rw [lo i
        (Nat.le_of_lt_succ (mem_range.mp hi)),map_zero,zero_mul])] at hz
      have e := congrArg (fun Q : ℝ[X] => Q.eval 1) hz
      simpa [norm d _ hd] using e
    exact lo k (Nat.le_of_lt_succ lt)
end ZonalShift

open ZonalShift in
theorem op4040_zonal_zero_mean (d m : ℕ) (hd : 2 ≤ d) (f : ℕ → ℝ) (hf : f 0=0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z) : ∀ k ≤ m, f k=0 := by
  let g := fun k => f k/zoneEigen d k
  let a := ((d:ℝ)-1)/2
  have da : (2:ℝ) ≤ d := by exact_mod_cast hd
  have e : JF.L a a (poly d m g) = -poly d m f := by
    rw [diagonal d m hd g]
    unfold poly
    rw [←sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    by_cases h : k=0
    · simp [g,h,hf]
    have v : zoneEigen d k ≠ 0 := by
      exact ne_of_gt (by simpa [zoneEigen] using strict d hd (Nat.pos_of_ne_zero h))
    dsimp only
    rw [show -zoneEigen d k * g k = -f k by unfold g;field_simp,map_neg,neg_mul]
  have good (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : (JF.L a a (poly d m g)).eval x ≤ 0 := by
    rw [e,eval_neg,neg_nonpos]
    have l := hF (2*x-1) (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    rw [spherical_zonal_series_eq_sum_term] at l
    unfold poly
    rw [eval_finsetSum]
    refine l.trans (le_of_eq (sum_congr rfl fun k _ => ?_))
    rw [eval_mul,eval_C,←value,show (1+(2*x-1))/2=x by ring]
  exact independent d m hd f (neg_eq_zero.mp (e.symm.trans
    (noSource a (by unfold a;linarith) _ good)))
