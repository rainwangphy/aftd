import AFTD.Prelude
import AFTD.Kb.Tcs.C

/-!
# op4040_bounded_mode_energy

Topic: combinatorics   Node: 22f789dd0292

Provenance: helper lemma. OP-4040, IN-2560. Mixed radial midpoint route related to arXiv:2612.17520 and arXiv:2612.00830. For background on the continued fraction see https://www.mdpi.com/2227-7390/10/20/3903 Example 2.

A positive solution V, eventually bounded above, with derivative W and second derivative QV for nonnegative nonincreasing Q on the positive ray is nonincreasing and satisfies QV²−W² tending to zero at infinity.
-/

set_option maxHeartbeats 2200000
namespace ProfileEnergy
open Filter Topology

lemma slope (V W : ℝ → ℝ) (d : ∀ t : ℝ, 0 < t → HasDerivAt V (W t) t)
    (m : MonotoneOn W (Set.Ioi 0)) (x y : ℝ) (hx : 0 < x) (h : x < y) :
    W x ≤ (V y-V x)/(y-x) ∧ (V y-V x)/(y-x) ≤ W y := by
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope V W h
    (fun t ht => (d t (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => d t (hx.trans ht.1))
  rw [←e]
  exact ⟨m hx (hx.trans hc.1) hc.1.le,m (hx.trans hc.1) (hx.trans h) hc.2.le⟩

lemma vanish (C x : ℝ) : Tendsto (fun t : ℝ => C/(t-x)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id |>.congr
    (fun t => show t + -x = t-x from (sub_eq_add_neg t x).symm))

end ProfileEnergy

open Filter Topology ProfileEnergy in
theorem op4040_bounded_mode_energy (Q V W : ℝ → ℝ)
    (hq : ∀ x : ℝ, 0 < x → 0 ≤ Q x)
    (aq : AntitoneOn Q (Set.Ioi 0))
    (hv : ∀ x : ℝ, 0 < x → 0 < V x)
    (dv : ∀ x : ℝ, 0 < x → HasDerivAt V (W x) x)
    (dw : ∀ x : ℝ, 0 < x → HasDerivAt W (Q x*V x) x)
    (b : ∃ C : ℝ, ∀ᶠ x in atTop, V x ≤ C) :
    AntitoneOn V (Set.Ioi 0) ∧
    Tendsto (fun x => Q x*(V x)^2-(W x)^2) atTop (𝓝 0) := by
  have mw : MonotoneOn W (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun x hx => (dw x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (dw x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    have p : 0 < x := interior_subset hx
    rw [(dw x p).deriv]
    exact mul_nonneg (hq x p) (hv x p).le
  have nw (x : ℝ) (hx : 0 < x) : W x ≤ 0 := by
    obtain ⟨C,hC⟩ := b
    apply ge_of_tendsto (vanish (C-V x) x)
    filter_upwards [eventually_gt_atTop x,hC] with t ht ht'
    exact (ProfileEnergy.slope V W dv mw x t hx ht).1.trans
      (div_le_div_of_nonneg_right (sub_le_sub ht' le_rfl) (sub_nonneg.mpr ht.le))
  have av : AntitoneOn V (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun x hx => (dv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (dv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    have p : 0 < x := interior_subset hx
    rw [(dv x p).deriv]
    exact nw x p
  have tw : Tendsto W atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (vanish (-V 1) 1)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
      exact le_trans (div_le_div_of_nonneg_right
        (by linarith [hv x (one_pos.trans hx)]) (sub_nonneg.mpr hx.le))
        (ProfileEnergy.slope V W dv mw 1 x one_pos hx).2
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx using nw x hx
  have mq : MonotoneOn (fun t => -(Q t*V t)) (Set.Ioi 0) := by
    intro x hx y hy h
    exact neg_le_neg (mul_le_mul (aq hx hy h) (av hx hy h) (hv y hy).le (hq x hx))
  have tq : Tendsto (fun t => Q t*(V t)^2) atTop (𝓝 0) := by
    have u : Tendsto (fun t : ℝ => -W 1/(t-1)*V 1) atTop (𝓝 0) := by
      simpa using (vanish (-W 1) 1).mul_const (V 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact mul_nonneg (hq t ht) (sq_nonneg _)
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    have p := one_pos.trans ht
    have e := (ProfileEnergy.slope (fun x => -W x) _ (fun x hx => (dw x hx).neg)
      mq 1 t one_pos ht).2
    have le : Q t*V t ≤ -W 1/(t-1) := by
      rw [le_div_iff₀ (sub_pos.mpr ht)]
      rw [div_le_iff₀ (sub_pos.mpr ht)] at e
      linarith only [e,nw t p]
    rw [sq,←mul_assoc]
    exact mul_le_mul le (av (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 1)) p ht.le) (hv t p).le
      (div_nonneg (neg_nonneg.mpr (nw 1 one_pos)) (sub_nonneg.mpr ht.le))
  exact ⟨av,by simpa using tq.sub (tw.pow 2)⟩
