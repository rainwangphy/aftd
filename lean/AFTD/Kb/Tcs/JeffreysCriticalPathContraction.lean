import AFTD.Prelude
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace

/-!
# jeffreys_critical_path_contraction

Topic: information   Node: 801b726908a9

Provenance: helper lemma. AFTD argument for OP-3413, arXiv:2612.13851, Conjecture 1, Theorem 3 and Appendix C. The paper proves strict excess above the critical order and gives a reduction to binary inputs. Auxiliary estimate for the binary upper bound through the critical order.

For 1<b≤c and 0<h≤1 take real functions A,B satisfying ErasedBinary.comparisonOn c b A B at every t in [h,1]. This means both values are nonnegative with derivatives x/(2(b−t)) and y/(2(b−t)) such that the sum of (x/2−A−cA²/2)/(1+tA) and its analogue with y,B is nonnegative. Then log(1+hA(h))+log(1+hB(h)) is at most h(b−1)/(b−h) times log(1+A(1))+log(1+B(1)).
-/

namespace ErasedBinary
noncomputable section
open Real
set_option maxHeartbeats 2000000

lemma growth {f : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (d : ∀ t ∈ Set.Icc a b, ∃ v, HasDerivAt f v t ∧ 0 ≤ v) : f a ≤ f b := by
  have h : MonotoneOn f (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · intro x hx
      exact (d x hx).choose_spec.1.continuousAt.continuousWithinAt
    · intro x hx
      exact (d x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨v,dx,p⟩ := d x (interior_subset hx)
      rwa [dx.deriv]
  exact h (Set.left_mem_Icc.mpr ab) (Set.right_mem_Icc.mpr ab) ab

lemma entropy {x : ℝ} (hx : 0 ≤ x) :
    (1+x)*log (1+x)-x ≤ x^2/2 := by
  let f := fun t : ℝ => t^2/2+t-(1+t)*log (1+t)
  have h : f 0 ≤ f x := by
    apply growth hx
    intro t ht
    have p := ht.1
    have a : 0 < 1+t := by positivity
    have d := hasDerivAt_id' t
    have e := d.const_add 1
    refine ⟨_,(((d.pow 2).div_const 2).add d).sub (e.mul (e.log a.ne')),?_⟩
    change 0 ≤ (2:ℝ)*t^(2-1:ℕ)*1/2+1-(1*log (1+t)+(1+t)*(1/(1+t)))
    rw [mul_one_div_cancel a.ne']
    norm_num
    linarith only [log_le_sub_one_of_pos a]
  simp [f] at h
  linarith only [h]

def along (b : ℝ) (w : ℝ → ℝ) (t : ℝ) := (b-t)/t*log (1+t*w t)

lemma payment {b c w h v : ℝ} (wh : 0 ≤ w) (hp : 0 < h) (hb : h < b) (hu : b ≤ c) :
    h^2*((v/2-w)-c*w^2/2)/(1+h*w) ≤
      h^2*(((-1)*h-(b-h)*1)/h^2 * log (1+h*w)
        + (b-h)/h*((1*w+h*(v/(2*(b-h))))/(1+h*w))) := by
  have den : 0 < 1+h*w := by positivity
  have diff := sub_pos.mpr hb
  have bp := hp.trans hb
  have e := (mul_le_mul_of_nonneg_left (entropy (mul_nonneg hp.le wh)) bp.le).trans
    (mul_le_mul_of_nonneg_right hu (by positivity))
  have change_var :
      h^2*(((-1)*h-(b-h)*1)/h^2 * log (1+h*w)
        + (b-h)/h*((1*w+h*(v/(2*(b-h))))/(1+h*w))) =
      (h^2*(v/2-w)-b*((1+h*w)*log (1+h*w)-h*w))/(1+h*w) := by
    field_simp
    ring
  rw [change_var]
  apply div_le_div_of_nonneg_right _ den.le
  linarith only [e]

lemma dalong {b c h v : ℝ} {w : ℝ → ℝ} (wh : 0 ≤ w h) (hp : 0 < h) (hb : h < b)
    (hu : b ≤ c) (d : HasDerivAt w (v/(2*(b-h))) h) :
    ∃ k, HasDerivAt (along b w) k h ∧
      ((v/2-w h)-c*(w h)^2/2)/(1+h*w h) ≤ k := by
  have a := hasDerivAt_id' h
  have p : 0 < 1+h*w h := by positivity
  have u := (a.const_sub b).div a hp.ne'
  have z := ((a.mul d).const_add 1).log p.ne'
  refine ⟨_,u.mul z,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < h^2 by positivity)
  rw [← mul_div_assoc]
  simpa only [zero_sub,add_zero,zero_add,Function.comp_apply,id_eq,Pi.div_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
    using payment (v:=v) wh hp hb hu

def comparisonOn (c b : ℝ) (A B : ℝ → ℝ) (h : ℝ) :=
  ∃ x y : ℝ,
    HasDerivAt A (x/(2*(b-h))) h ∧ HasDerivAt B (y/(2*(b-h))) h ∧
    0 ≤ A h ∧ 0 ≤ B h ∧
    0 ≤ (x/2-A h-c*(A h)^2/2)/(1+h*A h) + (y/2-B h-c*(B h)^2/2)/(1+h*B h)

end
end ErasedBinary

theorem jeffreys_critical_path_contraction {b c h : ℝ}
    (bh : 1 < b) (bc : b ≤ c) (hp : 0 < h) (hu : h ≤ 1)
    (A B : ℝ → ℝ) (localBound : ∀ t ∈ Set.Icc h 1, ErasedBinary.comparisonOn c b A B t) :
    Real.log (1+h*A h) + Real.log (1+h*B h) ≤
      h*((b-1)/(b-h))*(Real.log (1+A 1)+Real.log (1+B 1)) := by
  let f := fun t => ErasedBinary.along b A t + ErasedBinary.along b B t
  have step : f h ≤ f 1 := by
    apply ErasedBinary.growth hu
    intro t ht
    obtain ⟨x,y,dx,dy,px,py,cost⟩ := localBound t ht
    obtain ⟨a,da,la⟩ := ErasedBinary.dalong px (hp.trans_le ht.1) (ht.2.trans_lt bh) bc dx
    obtain ⟨d,dd,ld⟩ := ErasedBinary.dalong py (hp.trans_le ht.1) (ht.2.trans_lt bh) bc dy
    exact ⟨_,da.add dd,cost.trans (add_le_add la ld)⟩
  simp only [f,ErasedBinary.along,div_one,one_mul] at step
  have hb := sub_pos.mpr (hu.trans_lt bh)
  field_simp at step ⊢
  linarith only [step]
