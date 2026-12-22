import AFTD.Prelude

/-!
# op4040_profile_limit

Topic: combinatorics   Node: e2476053ba99

Provenance: helper lemma. OP-4040, IN-2560. Mixed radial midpoint route related to arXiv:2612.17520 and arXiv:2612.00830. For background on the continued fraction see https://www.mdpi.com/2227-7390/10/20/3903 Example 2.

For positive P,b every bounded profile 0≤R≤1 solving x(1+x)R′ = P+b−(P+(P+1/2)x)R−b(1+x)R² on the positive ray has a finite limit at infinity for its logarithmic primitive L with L′=bR/x.
-/

set_option maxHeartbeats 1800000

open Filter Topology in
theorem op4040_profile_limit (P b : ℝ) (hp : 0 < P) (hb : 0 < b)
    (R L : ℝ → ℝ) (h : ∀ x : ℝ, 0 < x →
      0 ≤ R x ∧ R x ≤ 1 ∧
      HasDerivAt R ((P+b-(P+(P+1/2)*x)*R x-b*(1+x)*(R x)^2)/(x*(1+x))) x ∧
      HasDerivAt L (b*(R x/x)) x) :
    ∃ c : ℝ, Tendsto L atTop (𝓝 c) := by
  let F := fun x => b*R x+P*L x + b*(P+b)/x
  have d (x : ℝ) (hx : 0 < x) : ∃ y, HasDerivAt F y x ∧ y ≤ 0 := by
    obtain ⟨hr,_,dr,dl⟩ := h x hx
    refine ⟨_, ((dr.const_mul b).add (dl.const_mul P)).add
      ((hasDerivAt_const x (b*(P+b))).div (hasDerivAt_id' x) hx.ne'), ?_⟩
    field_simp
    linarith only [show 0 ≤ 2*b*(P + b + x^2*R x/2 + b*x*(1+x)*(R x)^2) by positivity]
  have a : AntitoneOn F (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun x hx => (d x hx).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun x hx => (d x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
    intro x hx
    obtain ⟨y,dy,hy⟩ := d x (interior_subset hx)
    rwa [dy.deriv]
  have m : MonotoneOn L (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun x hx => (h x hx).2.2.2.continuousAt.continuousWithinAt
    · exact fun x hx => (h x (interior_subset hx)).2.2.2.differentiableAt.differentiableWithinAt
    intro x hx
    have p : 0 < x := interior_subset hx
    rw [(h x p).2.2.2.deriv]
    exact mul_nonneg hb.le (div_nonneg (h x p).1 p.le)
  let g := fun x => L (max 1 x)
  have pos (x : ℝ) : 0 < max 1 x := lt_of_lt_of_le one_pos (le_max_left _ _)
  have mg : Monotone g := fun x y hxy => m (pos x) (pos y) (max_le_max le_rfl hxy)
  have bg : BddAbove (Set.range g) := by
    refine ⟨F 1/P, ?_⟩
    rintro _ ⟨x,rfl⟩
    apply (le_div_iff₀ hp).mpr
    apply le_trans _ (a (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 1)) (pos x) (le_max_left _ _))
    have h1 := mul_nonneg hb.le (h _ (pos x)).1
    have h2 := div_nonneg (mul_nonneg hb.le (add_nonneg hp.le hb.le)) (pos x).le
    unfold F g
    linarith only [h1,h2]
  refine ⟨_, (tendsto_atTop_ciSup mg bg).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  exact congrArg L (max_eq_right hx)
