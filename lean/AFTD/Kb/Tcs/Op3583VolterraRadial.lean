import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583VolterraNegative
import AFTD.Kb.Tcs.Op3583VolterraSlope
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op3583RadialRec
import AFTD.Kb.Tcs.Rate

/-!
# op3583_volterra_radial

Topic: combinatorics   Node: 4a7dbad93fd2

Provenance: helper lemma. OP-3583, arXiv:2612.17520, Conjecture 4.3. New comparison via radial transport and cancellation over all radii.

The radial weights of all nonconstant angular modes satisfy the hypotheses of the conditional negativity inequality, using the explicit integral kernel J(s,t)=G(t)∫_s^t (1−exp(−2(t−x)))/(2G(x)) dx.
-/

open Finset Real MeasureTheory
namespace PowerSweep
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 4100
variable (G : ℝ → ℝ)
def prim (t : ℝ) := ∫ x in (0:ℝ)..t, 1/G x
def rise (t : ℝ) := ∫ x in (0:ℝ)..t, (exp x)^2/G x
def lag (s t : ℝ) := G t*(rise G t-rise G s)/(exp t)^2
def inc (s t : ℝ) := (G t*(prim G t-prim G s)-lag G s t)/2
def base (s t : ℝ) := (exp t/exp s+exp s/exp t)/2
def rate (s t : ℝ) := (1-(exp s)^2/(exp t)^2)/2

lemma dr (t : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (hg : Continuous G)
    (pg : ∀ t, 0 ≤ t → 0<G t) (ht : 0 ≤ t) :
    HasDerivAt (fun y => ∫ x in (0:ℝ)..y, f x/G x) (f t/G t) t := by
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht]
    exact hf.continuousOn.div hg.continuousOn fun y hy => (pg y hy.1).ne'
  · exact (hf.measurable.div hg.measurable).stronglyMeasurable.stronglyMeasurableAtFilter
  exact hf.continuousAt.div hg.continuousAt (pg t ht).ne'

lemma dbase (s t : ℝ) : HasDerivAt (fun x => base x t)
    (-rate s t * (exp t/exp s)) s := by
  have ps := exp_pos s
  have pt := exp_pos t
  convert (((hasDerivAt_const s (exp t)).div (hasDerivAt_exp s) ps.ne').add
    ((hasDerivAt_exp s).div_const (exp t))).div_const 2 using 1 <;> try rfl
  unfold rate
  field_simp
  ring

lemma left (s t : ℝ) (hg : Continuous G) (pg : ∀ t, 0 ≤ t → 0<G t) (hs : 0 ≤ s) :
    HasDerivAt (fun x => inc G x t) (-rate s t * (G t/G s)) s := by
  have dp : HasDerivAt (prim G) (1/G s) s := dr G s _ continuous_const hg pg hs
  have dw : HasDerivAt (rise G) ((exp s)^2/G s) s :=
    dr G s _ (continuous_exp.pow 2) hg pg hs
  have ps := pg s hs
  have pt := exp_pos t
  convert (((dp.const_sub (prim G t)).const_mul (G t)).sub
    (((dw.const_sub (rise G t)).const_mul (G t)).div_const ((exp t)^2))).div_const 2 using 1 <;> try rfl
  unfold rate
  field_simp
  ring

lemma right (s t : ℝ) (a : ℝ) (hg : Continuous G) (pg : ∀ t, 0 ≤ t → 0<G t)
    (ht : 0 ≤ t) (dg : HasDerivAt G (a*G t) t) :
    HasDerivAt (lag G s) (1-(2-a)*lag G s t) t ∧
    HasDerivAt (inc G s) (a*inc G s t+lag G s t) t := by
  have dp : HasDerivAt (prim G) (1/G t) t := dr G t _ continuous_const hg pg ht
  have dw : HasDerivAt (rise G) ((exp t)^2/G t) t :=
    dr G t _ (continuous_exp.pow 2) hg pg ht
  have ps := pg t ht
  have pt := exp_pos t
  have dz : HasDerivAt (lag G s) (1-(2-a)*lag G s t) t := by
    convert (dg.mul (dw.sub_const (rise G s))).div ((hasDerivAt_exp t).pow 2)
      (pow_ne_zero _ pt.ne') using 1 <;> try rfl
    simp only [Pi.pow_apply,Pi.mul_apply]
    unfold lag
    field_simp
    ring
  refine ⟨dz,?_⟩
  convert ((dg.mul (dp.sub_const (prim G s))).sub dz).div_const 2 using 1 <;> try rfl
  unfold inc
  field_simp
  ring

lemma radialContinuous (d : ℝ) (p j : ℕ) :
    Continuous (fun t => op3583_radial_term d p j (exp (t/p))) := by
  suffices h : ∀ b, Continuous (fun t => (op3583_radial_rec j b t).1) ∧
      Continuous (fun t => (op3583_radial_rec j b t).2) from
    (h _).1.comp (continuous_exp.comp (continuous_id.div_const (p:ℝ)))
  induction j with
  | zero => intro b; exact ⟨continuous_const,continuous_const⟩
  | succ k ih =>
    intro b
    obtain ⟨h1,h2⟩ := ih (b-2)
    simp only [op3583_radial_rec] at *
    constructor <;> fun_prop

end
end PowerSweep

open Polynomial Finset in
theorem op3583_volterra_radial (d : ℝ) (hd : 2 ≤ d) (p j : ℕ) (hj : j < p) :
    let G := fun u => op3583_radial_term d p j (Real.exp (u/p))
    ∃ a : ℝ → ℝ, PowerSweep.Data G a (PowerSweep.inc G) (PowerSweep.lag G) := by
  obtain ⟨a,pg,dg,u,l,da⟩ := op3583_volterra_slope d hd p j hj
  have hg := PowerSweep.radialContinuous d p j
  refine ⟨a,pg,dg,u,l,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨v,dv,pv,lv⟩ := da t ht
    exact ⟨v,dv,pv,lv.trans (by nlinarith [sq_nonneg (1-a t)])⟩
  · intro s _
    simp [PowerSweep.inc,PowerSweep.lag]
  · intro s t hs ht
    exact (PowerSweep.right _ s t _ hg pg (hs.trans ht) (dg t (hs.trans ht))).2
  intro s t hs ht
  exact (PowerSweep.right _ s t _ hg pg (hs.trans ht) (dg t (hs.trans ht))).1
