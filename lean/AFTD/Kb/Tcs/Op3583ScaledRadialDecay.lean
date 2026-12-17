import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op3583RadialRecOde
import AFTD.Kb.Tcs.Op3583RadialRec
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace

/-!
# op3583_scaled_radial_decay

Topic: combinatorics   Node: 86ea238df3a7

Provenance: helper lemma. OP-3583, arXiv:2612.17520, Conjecture 4.3. New comparison via radial transport and cancellation over all radii.

Dividing outward transport by the leading power makes every nonconstant mode decay at least as the reciprocal of the target radius. Use op3583_radial_rec_ode to prove G(x)/x^(p−1) is antitone on [1,∞), then clear positive denominators.
-/

open Polynomial Finset in
theorem op3583_scaled_radial_decay (d : ℝ) (hd : 2 ≤ d) (p j : ℕ) (hj : j < p)
    (s t : ℝ) (hs : 1 ≤ s) (ht : s ≤ t) :
    op3583_radial_term d p j t / op3583_radial_term d p j s * (s/t)^p ≤ s/t := by
  let G := op3583_radial_term d p j
  let Q := fun t => (op3583_radial_rec j (2*p+d-3) t).2
  have hj' : (j:ℝ)+1 ≤ p := by exact_mod_cast hj
  have pp : (1:ℕ) ≤ p := by omega
  have a (x : ℝ) (hx : 1 ≤ x) :=
    op3583_radial_rec_ode j (2*p+d-3) (by linarith) x hx
  have h (x : ℝ) (hx : 1 ≤ x) :
      ∃ v, HasDerivAt (fun u => G u/u^(p-1)) v x ∧ v ≤ 0 := by
    have dG : HasDerivAt G (Q x) x := (a x hx).2.2.2.1
    have pos : 0<x := by linarith
    refine ⟨_,dG.fun_div (hasDerivAt_pow (p-1) x) (by positivity),?_⟩
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have le : x*Q x ≤ (↑(p-1:ℕ):ℝ)*G x := by
      have lg : x*Q x ≤ j*G x := (a x hx).2.2.1
      rw [Nat.cast_sub pp,Nat.cast_one]
      exact lg.trans (mul_le_mul_of_nonneg_right (by linarith) (a x hx).1.le)
    apply nonpos_of_mul_nonpos_right _ pos
    have e : (↑(p-1:ℕ):ℝ)*x^(p-1-1)*x = (↑(p-1:ℕ):ℝ)*x^(p-1) := by
      cases p-1 with
      | zero => simp
      | succ k => simp [pow_succ,mul_assoc]
    nlinarith only [congrArg (fun u => G x*u) e,mul_le_mul_of_nonneg_right le (pow_pos pos (p-1)).le]
  have anti : AntitoneOn (fun u => G u/u^(p-1)) (Set.Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun x hx => (h x hx).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun x hx => (h x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
    intro x hx
    obtain ⟨v,dv,lv⟩ := h x (interior_subset hx)
    rwa [dv.deriv]
  have d := anti (Set.mem_Ici.mpr hs) (Set.mem_Ici.mpr (hs.trans ht)) ht
  have ps : 0<s := by linarith
  have pt : 0<t := by linarith
  have gs : 0<G s := (a s hs).1
  change G t/G s*(s/t)^p ≤ s/t
  rw [show (s/t)^p=(s/t)^(p-1)*(s/t) by rw [←pow_succ,Nat.sub_add_cancel pp],
    ←mul_assoc,div_pow]
  apply mul_le_of_le_one_left (by positivity)
  field_simp at d ⊢
  exact d
