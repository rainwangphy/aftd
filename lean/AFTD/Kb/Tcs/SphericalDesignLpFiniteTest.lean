import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalTailEnergy
import AFTD.Kb.Tcs.Op4040ContactQuadrature
import AFTD.Kb.Tcs.Op4040OptimizerLowBand
import AFTD.Kb.Tcs.SphericalDesignLpDualBound

/-!
# spherical_design_lp_finite_test

Topic: combinatorics   Node: e2cc164f73e2

Provenance: helper lemma. OP-4252, IN-2597. Finite verification of the infinite tail in the design LP of Hexagon 2612.00434v1, Section 1. Uses the adjacent-mode estimate from op4040_optimizer_low_band and the fixed-cutoff duality in op4040_contact_quadrature.

Fix d ≥ 3, strength p and a normalized feasible design LP test F of cutoff m with both endpoint values positive. Test a cutoff k by requiring the adjacent-mode energy at every interior zero x of F to be at most (1−x²)/F(1)². Every sufficiently large k passes. For any passing k ≥ max(m,p), F is optimal at cutoff k if and only if it is optimal against every finite degree.
-/

open Finset Filter
set_option maxHeartbeats 2500000

theorem spherical_design_lp_finite_test (d p m : ℕ) (hd : 3 ≤ d)
    (f : ℕ → ℝ) (hf : f 0 = 1)
    (ht : ∀ j : ℕ, p < j → j ≤ m → f j ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (left : 0 < spherical_zonal_series d m f (-1))
    (right : 0 < spherical_zonal_series d m f 1) :
    let F := spherical_zonal_series d m f
    let test := fun k : ℕ => ∀ x : ℝ, |x| < 1 → F x = 0 →
      (1-x^2)*spherical_zonal_term d (k+1) x ^ 2 +
        (spherical_zonal_term d k x - x*spherical_zonal_term d (k+1) x)^2 ≤
        (1-x^2)*(1 / F 1)^2
    (∀ᶠ k in atTop, test k) ∧
      ∀ k : ℕ, m ≤ k → p ≤ k → test k →
        (IsGreatest (spherical_design_lp_values d p) (F 1) ↔
          ∀ g : ℕ → ℝ, g 0 = 1 → (∀ j, p < j → j ≤ k → g j ≤ 0) →
            (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d k g z) →
            spherical_zonal_series d k g 1 ≤ F 1) := by
  classical
  intro F test
  have two : 2 ≤ d := by omega
  have pb : 0 < 1 / F 1 := one_div_pos.mpr right
  constructor
  · let T : Set ℝ := {x | |x| < 1 ∧ F x = 0}
    have fin : T.Finite := (ZonalShift.finiteContacts d m two f hf).subset
      (fun x hx => ⟨hx.1.le,Or.inr hx.2⟩)
    have good : ∀ᶠ k : ℕ in atTop, ∀ x ∈ T,
        (1-x^2)*spherical_zonal_term d (k+1) x ^ 2 +
          (spherical_zonal_term d k x - x*spherical_zonal_term d (k+1) x)^2 ≤
          (1-x^2)*(1 / F 1)^2 :=
      (eventually_all_finite fin).mpr fun x hx => (spherical_zonal_tail_energy d hd x hx.1 _ pb).1
    exact good.mono fun k h x hx hz => h x ⟨hx,hz⟩
  intro k km kp safe
  constructor
  · intro best g g0 gt gF
    exact best.2 ⟨k,g,g0,gt,gF,rfl⟩
  intro best
  let g (j : ℕ) := if j ≤ m then f j else 0
  have eg : spherical_zonal_series d k g = F := funext (DesignMass.extend d m k km f)
  have gt (j : ℕ) (pj : p < j) (_ : j ≤ k) : g j ≤ 0 := by
    unfold g
    split
    · exact ht _ pj (by assumption)
    · exact le_rfl
  obtain ⟨ι,s,w,z,pos,mass,mom,one⟩ :=
    op4040_contact_quadrature d p k two g (by simp [g,hf]) gt (by rw [eg];exact hF)
      (by rw [eg];exact best)
  rw [eg] at pos one
  have endpoint : (∑ i ∈ s, if z i = 1 then w i else 0) = 1 / F 1 :=
    (eq_div_iff right.ne').mpr one
  have full (j : ℕ) (hj : 1 ≤ j) :
      let u := ∑ i ∈ s, w i * spherical_zonal_term d j (z i)
      0 ≤ u ∧ (j ≤ p → u = 0) := by
    by_cases small : j ≤ k
    · exact ⟨(mom j hj small).1,fun h => (mom j hj small).2 (Or.inl h)⟩
    refine ⟨?_,fun h => (small (h.trans kp)).elim⟩
    have add : (∑ i ∈ s, if z i = 1 then w i else 0) ≤
        ∑ i ∈ s, (w i * spherical_zonal_term d j (z i) + w i * (1/F 1)) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hw,hz,hx⟩ := pos i hi
      split
      · rename_i h
        rw [h,(spherical_zonal_term_one d j two).1,mul_one]
        exact le_add_of_nonneg_right (mul_nonneg hw pb.le)
      · rename_i h
        have root := hx.resolve_left h
        have inside : |z i| < 1 := by
          refine hz.lt_of_ne ?_
          intro he
          rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with h1|hm
          · exact h h1
          · rw [hm] at root
            exact left.ne' root
        have val := (spherical_zonal_tail_energy d hd (z i) inside _ pb).2 k
          (safe (z i) inside root) j (lt_of_not_ge small)
        rw [← mul_add]
        exact mul_nonneg hw (by linarith only [(abs_le.mp val).1])
    rw [endpoint,sum_add_distrib,←sum_mul,mass,one_mul] at add
    linarith only [add]
  refine ⟨⟨m,f,hf,ht,hF,rfl⟩,?_⟩
  intro y hy
  have v := spherical_design_lp_dual_bound d p two s w z
    (fun i hi => ⟨(pos i hi).1,(pos i hi).2.1⟩) mass full y hy
  exact le_of_mul_le_mul_left (v.trans one.ge) (by rw [endpoint];exact pb)
