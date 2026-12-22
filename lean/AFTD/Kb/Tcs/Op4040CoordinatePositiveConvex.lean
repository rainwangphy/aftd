import AFTD.Prelude

/-!
# op4040_coordinate_positive_convex

Topic: combinatorics   Node: 947895898dc2

Provenance: helper lemma. OP-4040. IN-2547. Mixed midpoint approach. This step connects the all-degree radial moment polynomials to the scalar derivative test. See experiments 73124 and 73151.

For p at least two, the positive inverse to 1/(sinh² x cosh^(2p−2) x) is convex on the positive ray.
-/

set_option maxHeartbeats 1500000
open Real

theorem op4040_coordinate_positive_convex (p : ℕ) (hp : 2 ≤ p)
    (ρ : ℝ → ℝ) (hρ : ∀ a : ℝ, 0 < a → 0 < ρ a)
    (he : ∀ a : ℝ, 0 < a → a*(Real.sinh (ρ a))^2*(Real.cosh (ρ a))^(2*(p-1))=1) :
    ConvexOn ℝ (Set.Ioi 0) ρ := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2*(p-1) = n+1 := ⟨2*(p-1)-1,by omega⟩
  let F := fun x => (sinh x ^ 2 * cosh x ^ (n+1))⁻¹
  have inv (a : ℝ) (ha : 0 < a) : F (ρ a) = a := by
    have e := he a ha
    rw [hn, mul_assoc] at e
    exact (eq_inv_of_mul_eq_one_left e).symm
  let D := fun x => -(2/(sinh x ^ 3 * cosh x ^ n) +
    ((n:ℝ)+1)/(sinh x * cosh x ^ (n+2)))
  have d (x : ℝ) (hx : 0 < x) : HasDerivAt F (D x) x := by
    have hs := sinh_pos_iff.mpr hx
    have hc := cosh_pos x
    convert! (((hasDerivAt_sinh x).pow 2).mul
      ((hasDerivAt_cosh x).pow (n+1))).inv (by simp only [Pi.mul_apply, Pi.pow_apply]; positivity) using 1
    unfold D
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.mul_apply, Pi.pow_apply, pow_succ]
    field_simp
    ring
  have c : ContinuousOn F (Set.Ioi 0) := fun x hx => (d x hx).continuousAt.continuousWithinAt
  have a : StrictAntiOn F (Set.Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi _) c
    intro x hx
    have h : 0 < x := interior_subset hx
    rw [(d x h).deriv]
    have hs := sinh_pos_iff.mpr h
    have hc := cosh_pos x
    exact neg_neg_of_pos (by positivity)
  have cv : ConvexOn ℝ (Set.Ioi 0) F := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ioi _) c
      (fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx y hy hxy
    have h : 0 < x := interior_subset hx
    have h' : 0 < y := interior_subset hy
    rw [(d x h).deriv,(d y h').deriv]
    have hs := sinh_pos_iff.mpr h
    have hc := cosh_pos x
    have ls := sinh_strictMono.monotone hxy
    have lc := cosh_strictMonoOn.monotoneOn h.le h'.le hxy
    apply neg_le_neg
    apply add_le_add
    · apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      gcongr
    · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy u v hu hv huv
  have b := (convex_Ioi (0:ℝ)) hx hy hu hv huv
  have b' := (convex_Ioi (0:ℝ)) (hρ x hx) (hρ y hy) hu hv huv
  apply (a.le_iff_ge b' (hρ _ b)).mp
  rw [inv _ b]
  simpa only [inv x hx, inv y hy] using cv.2 (hρ x hx) (hρ y hy) hu hv huv
