import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583RadialRec

/-!
# op3583_radial_rec_ode

Topic: combinatorics   Node: c40698ad400c

Provenance: helper lemma. Helper for a sufficient condition for the sign in arXiv:2612.17520, equations (5) and (6), towards OP-3583.

For b ≥ 2j−1 and t ≥ 1 the first component P of the radial recurrence is positive, the second component Q is its derivative, 0 ≤ tQ ≤ jP, and the derivative of Q obeys the displayed second-order equation.
-/

open Finset Filter Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem op3583_radial_rec_ode (j : ℕ) (b : ℝ) (hb : 2*(j : ℝ)-1 ≤ b)
    (t : ℝ) (ht : 1 ≤ t) :
    let P := fun u => (op3583_radial_rec j b u).1
    let Q := fun u => (op3583_radial_rec j b u).2
    0 < P t ∧ 0 ≤ Q t ∧ t * Q t ≤ j * P t ∧ HasDerivAt P (Q t) t ∧
      ∃ v : ℝ, HasDerivAt Q v t ∧
        (t^2-1)*v = b*t*Q t - (j : ℝ)*(b+1-j)*P t := by
  induction j generalizing b with
  | zero =>
    dsimp only [op3583_radial_rec,Nat.rec]
    refine ⟨by norm_num,by norm_num,by norm_num,hasDerivAt_const t 1,0,
      hasDerivAt_const t 0,by norm_num⟩
  | succ j ih =>
    have h : 2*(j : ℝ)+1 ≤ b := by push_cast at hb; linarith
    have hbj : 0 < b-j := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have htp : 0 < t := by linarith
    let P := fun u => (op3583_radial_rec j (b-2) u).1
    let Q := fun u => (op3583_radial_rec j (b-2) u).2
    obtain ⟨hp,hq,hbq,hp',v,hq',hv⟩ := ih (b-2) (by linarith)
    change 0 < P t at hp
    change 0 ≤ Q t at hq
    change t * Q t ≤ j * P t at hbq
    change HasDerivAt P (Q t) t at hp'
    change HasDerivAt Q v t at hq'
    change (t^2-1)*v = (b-2)*t*Q t - (j : ℝ)*(b-2+1-j)*P t at hv
    let U := fun u => (b*u*P u - (u^2-1)*Q u) / (b-j)
    let V := fun u => ((j : ℝ)+1)*P u
    have hu : t*P t ≤ U t := by
      unfold U
      rw [le_div_iff₀ hbj]
      linarith [mul_le_mul_of_nonneg_left hbq htp.le]
    have hder : HasDerivAt U (V t) t := by
      have a := (((hasDerivAt_const_mul (x := t) b).mul hp').sub
        ((((hasDerivAt_id' t).pow 2).sub_const 1).mul hq')).div_const (b-j)
      convert! a using 1
      unfold V
      rw [eq_div_iff hbj.ne']
      push_cast
      simp only [Pi.pow_apply]
      linarith
    change 0 < U t ∧ 0 ≤ V t ∧ t * V t ≤ (↑(j+1) : ℝ) * U t ∧ HasDerivAt U (V t) t ∧
      ∃ w : ℝ, HasDerivAt V w t ∧
        (t^2-1)*w = b*t*V t - (↑(j+1) : ℝ)*(b+1-↑(j+1))*U t
    push_cast
    refine ⟨(mul_pos htp hp).trans_le hu,by unfold V; positivity,?_,hder,_,
      hp'.const_mul ((j : ℝ)+1),?_⟩
    · unfold V
      linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ (j : ℝ)+1 by positivity)]
    · dsimp only [U,V]
      rw [show b + 1 - ((j : ℝ)+1) = b-j by ring]
      field_simp
      ring
