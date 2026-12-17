import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op3583RadialRecOde
import AFTD.Kb.Tcs.Op3583RadialRec
import AFTD.Kb.Tcs.G

/-!
# op3583_volterra_slope

Topic: combinatorics   Node: f8351d066e80

Provenance: helper lemma. OP-3583, arXiv:2612.17520, Conjecture 4.3. New comparison via radial transport and cancellation over all radii.

In the coordinate u=p log t, every monic radial polynomial of index j<p gives a positive function G with logarithmic derivative a less than one and 0≤a′≤2(1−a)² on the nonnegative half-line. For j>0 the derivative a is positive there. The mode j=0 has G=1.
-/

open Real Filter Topology
namespace LogRadial
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 4100

def slope (j : ℕ) (b x : ℝ) :=
  exp x * (op3583_radial_rec j b (exp x)).2 / (op3583_radial_rec j b (exp x)).1
def scale (x : ℝ) := 1-1/(exp x)^2

lemma ds (x : ℝ) : HasDerivAt scale (2*(1-scale x)) x := by
  have h : exp x ≠ 0 := (exp_pos x).ne'
  convert (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_const x (1:ℝ)).div
      ((hasDerivAt_exp x).pow 2) (pow_ne_zero _ h)) using 1 <;> try rfl
  simp only [Pi.pow_apply]
  unfold scale
  field_simp
  ring

lemma step {k : ℕ} {b x : ℝ} (hb : 2*((k+1:ℕ):ℝ)-1 ≤ b)
    (hn : x ≥ 0)
    {v : ℝ} (dv : HasDerivAt (fun t => scale t*slope k (b-2) t) v x)
    (hm : scale x*slope k (b-2) x ≤ k) :
    HasDerivAt (slope (k+1) b)
      ((((k:ℝ)+1)*(b-k))*v/(b-scale x*slope k (b-2) x)^2) x := by
  have pk : 0 < b-k := by push_cast at hb; linarith
  have p : 0 < b-scale x*slope k (b-2) x := by linarith
  let P := fun y => (op3583_radial_rec k (b-2) (exp y)).1
  have e := op3583_radial_rec_ode k (b-2) (by push_cast at hb; linarith) (exp x)
    (one_le_exp_iff.mpr hn)
  have ct : ContinuousAt P x := e.2.2.2.1.continuousAt.comp (continuous_exp.continuousAt)
  have ev : ∀ᶠ y in 𝓝 x, 0 < P y := ct.eventually (lt_mem_nhds e.1)
  have cd := (hasDerivAt_const x b).sub dv
  have ed : ∀ᶠ y in 𝓝 x, 0 < b-scale y*slope k (b-2) y :=
    cd.continuousAt.eventually (lt_mem_nhds p)
  have d : HasDerivAt (fun t => ((k:ℝ)+1)*(b-k)/(b-scale t*slope k (b-2) t))
        ((((k:ℝ)+1)*(b-k))*v/(b-scale x*slope k (b-2) x)^2) x := by
    convert (hasDerivAt_const x (((k:ℝ)+1)*(b-k))).div cd p.ne' using 1 <;> try rfl
    simp only [Pi.sub_apply]
    ring
  apply d.congr_of_eventuallyEq
  filter_upwards [ev,ed] with y py dy
  have ty := exp_pos y
  let Q := (op3583_radial_rec k (b-2) (exp y)).2
  have fac : (op3583_radial_rec (k+1) b (exp y)).1 =
      exp y * P y * (b-scale y*slope k (b-2) y)/(b-k) := by
    change (b*exp y*P y-((exp y)^2-1)*Q)/(b-k) = _
    change _ = exp y*P y*(b-(1-1/(exp y)^2)*(exp y*Q/P y))/(b-k)
    field_simp
  conv_lhs => unfold slope
  rw [fac]
  change exp y*(((k:ℝ)+1)*P y)/(exp y*P y*(b-scale y*slope k (b-2) y)/(b-k)) = _
  field_simp

lemma calc_slope (j : ℕ) (b x : ℝ) (hb : 2*(j:ℝ)-1 ≤ b) (hx : 0 ≤ x) :
    ∃ v : ℝ, HasDerivAt (slope j b) v x ∧ 0 ≤ v ∧ v ≤ 2*(j-slope j b x) := by
  induction j generalizing b with
  | zero =>
    have eq : slope 0 b=fun _=>0 := by ext y; simp [slope,op3583_radial_rec]
    rw [eq]
    exact ⟨0,hasDerivAt_const x 0,le_rfl,by simp⟩
  | succ k ih =>
    have bk : 2*(k:ℝ)-1 ≤ b-2 := by push_cast at hb; linarith
    obtain ⟨v,dv,pv,uv⟩ := ih (b-2) bk
    obtain ⟨pp,qp,lu,_⟩ := op3583_radial_rec_ode k (b-2) bk (exp x) (one_le_exp_iff.mpr hx)
    have p : 0 ≤ slope k (b-2) x := div_nonneg (mul_nonneg (exp_pos x).le qp) pp.le
    have u : slope k (b-2) x ≤ k := (div_le_iff₀ pp).2 lu
    have g : 1 ≤ (exp x)^2 := one_le_pow₀ (one_le_exp_iff.mpr hx)
    have q : 0 ≤ scale x := sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) g |>.trans (by norm_num))
    have r : 0 ≤ 1-scale x := by simp [scale]; positivity
    let m := scale x*slope k (b-2) x
    let w := 2*(1-scale x)*slope k (b-2) x + scale x*v
    have hm : m ≤ k := (mul_le_of_le_one_left p (by linarith : scale x ≤ 1)).trans u
    have pw : 0 ≤ w := by unfold w; positivity
    have hw : w ≤ 2*((k:ℝ)-m) := by
      unfold m w
      nlinarith only [mul_le_mul_of_nonneg_left uv q,mul_le_mul_of_nonneg_left u r]
    have dd : HasDerivAt (fun t => scale t*slope k (b-2) t) w x := (ds x).mul dv
    have pk : 0 < b-k := by push_cast at hb; linarith
    have pm : 0 < b-m := by linarith
    refine ⟨_,step hb hx dd hm,?_,?_⟩
    · change 0 ≤ (((k:ℝ)+1)*(b-k))*w/(b-m)^2
      positivity
    have eq : slope (k+1) b x = ((k:ℝ)+1)*(b-k)/(b-m) := by
      let P := (op3583_radial_rec k (b-2) (exp x)).1
      let Q := (op3583_radial_rec k (b-2) (exp x)).2
      have py : 0<P := pp
      have ty := exp_pos x
      have fac : (op3583_radial_rec (k+1) b (exp x)).1 = exp x * P * (b-m)/(b-k) := by
        change (b*exp x*P-((exp x)^2-1)*Q)/(b-k) = _
        change _ = exp x*P*(b-(1-1/(exp x)^2)*(exp x*Q/P))/(b-k)
        field_simp
      unfold slope
      rw [fac]
      change exp x*(((k:ℝ)+1)*P)/(exp x*P*(b-m)/(b-k)) = _
      field_simp
    rw [eq]
    push_cast
    change (((k:ℝ)+1)*(b-k))*w/(b-m)^2 ≤ 2*((k:ℝ)+1-((k:ℝ)+1)*(b-k)/(b-m))
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hw pk.le,sq_nonneg ((k:ℝ)-m)]

end
end LogRadial

open Polynomial Finset in
theorem op3583_volterra_slope (d : ℝ) (hd : 2 ≤ d) (p j : ℕ) (hj : j < p) :
    let G := fun u => op3583_radial_term d p j (Real.exp (u/p))
    ∃ a : ℝ → ℝ, (∀ t, 0 ≤ t → 0 < G t) ∧
      (∀ t, 0 ≤ t → HasDerivAt G (a t*G t) t) ∧
      (∀ t, 0 ≤ t → a t < 1) ∧
      ((∀ t, 0 ≤ t → 0 < a t) ∨ (a=fun _ => 0) ∧ (G=fun _ => 1)) ∧
      ∀ t, 0 ≤ t → ∃ v, HasDerivAt a v t ∧ 0 ≤ v ∧ v ≤ 2*(1-a t)^2 := by
  dsimp only
  let b := 2*(p:ℝ)+d-3
  have jj : (j:ℝ)+1 ≤ p := by exact_mod_cast hj
  have pp : 0 < (p:ℝ) := by linarith
  have hb : 2*(j:ℝ)-1 ≤ b := by unfold b; linarith
  have h (t : ℝ) (ht : 0 ≤ t) := op3583_radial_rec_ode j b hb (Real.exp (t/p))
    (Real.one_le_exp_iff.mpr (div_nonneg ht pp.le))
  have ub (t : ℝ) (ht : 0 ≤ t) : LogRadial.slope j b (t/p) ≤ j :=
    (div_le_iff₀ (h t ht).1).mpr (h t ht).2.2.1
  let a := fun t : ℝ => LogRadial.slope j b (t/p)/p
  refine ⟨a,(fun t ht => (h t ht).1),?_,?_,?_,?_⟩
  · intro t ht
    have e := (h t ht).1
    have c := (h t ht).2.2.2.1.comp t ((hasDerivAt_id' t).div_const (p:ℝ)).exp
    change HasDerivAt (fun y => (op3583_radial_rec j b (Real.exp (y/p))).1)
      (a t * (op3583_radial_rec j b (Real.exp (t/p))).1) t
    convert c using 1 <;> try rfl
    unfold a LogRadial.slope
    field_simp
  · intro t ht
    exact (div_lt_iff₀ pp).mpr (by linarith [ub t ht])
  · cases j with
    | zero =>
      right
      simp [a,LogRadial.slope,op3583_radial_term,op3583_radial_rec]
    | succ k =>
      left
      intro t ht
      have e := (h t ht).1
      have q := (op3583_radial_rec_ode k (b-2) (by push_cast at hb; linarith)
        _ (Real.one_le_exp_iff.mpr (div_nonneg ht pp.le))).1
      unfold a LogRadial.slope
      apply div_pos _ pp
      refine div_pos (mul_pos (Real.exp_pos _) ?_) e
      exact mul_pos (by positivity : 0 < (k:ℝ)+1) q
  · intro t ht
    obtain ⟨v,dv,pv,uv⟩ := LogRadial.calc_slope j b (t/p) hb (div_nonneg ht pp.le)
    have dt : HasDerivAt (fun y : ℝ => y / p) (1/p) t := (hasDerivAt_id' t).div_const _
    have de : HasDerivAt a (v*(1/p)/p) t := (HasDerivAt.comp (h₂ := LogRadial.slope j b) (h := fun y : ℝ => y/p) (h₂' := v) t dv dt).div_const (p:ℝ)
    refine ⟨_,de,?_,?_⟩
    · positivity
    unfold a
    have l : 1 ≤ (p:ℝ)-LogRadial.slope j b (t/p) := by linarith [ub t ht]
    field_simp
    nlinarith only [uv,jj,l,sq_nonneg (p-LogRadial.slope j b (t/p)-1)]
