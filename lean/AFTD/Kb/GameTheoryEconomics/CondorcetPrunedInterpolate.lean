import AFTD.Prelude

/-!
# condorcet_pruned_interpolate

Topic: social_choice   Node: 4abdbe0fa8ae

Provenance: helper lemma. OP-4157, IN-2563. Helper on the shared-branch route to the finite election problem at https://hexagonmath.org/pdf/2611.00898v1. The full proposed argument is in state/campaigns/condorcet_four_tools/pruned_gates.md.

In a grid cell with endpoints a and b and linearly interpolated prices p and q, the product of point and price admits an interpolated upper bound using an allowance of max(0,(b-a)(p-q))/4 at each endpoint. Any fixed later sequence gives an affine continuation with slope L and constant minus R. An affine charge with endpoint values c,f and a nonnegative incoming survival weight z preserve the bound w checked at both endpoints.
-/

set_option maxHeartbeats 1500000

theorem condorcet_pruned_interpolate
    (a b p q d e c f u z L R w : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hz : 0 ≤ z)
    (hd : a*p + max 0 ((b-a)*(p-q))/4 ≤ d)
    (he : b*q + max 0 ((b-a)*(p-q))/4 ≤ e)
    (ha : z*d + z*(1-a)*L - R - c ≤ w)
    (hb : z*e + z*(1-b)*L - R - f ≤ w) :
    let t := (1-u)*a + u*b
    let price := (1-u)*p + u*q
    z*(t*price) + z*(1-t)*L - R - ((1-u)*c + u*f) ≤ w := by
  dsimp only
  have hm : 0 ≤ 1-u := sub_nonneg.mpr hu'
  have pos : 0 ≤ u*(1-u) := mul_nonneg hu hm
  have small : u*(1-u) ≤ 1/4 := by nlinarith [sq_nonneg (u-1/2)]
  have curve : u*(1-u)*((b-a)*(p-q)) ≤ max 0 ((b-a)*(p-q))/4 := by
    calc
      _ ≤ u*(1-u)*max 0 ((b-a)*(p-q)) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) pos
      _ ≤ (1/4)*max 0 ((b-a)*(p-q)) :=
        mul_le_mul_of_nonneg_right small (le_max_left _ _)
      _ = _ := by ring
  have reward : ((1-u)*a + u*b)*((1-u)*p + u*q) ≤ (1-u)*d + u*e := by
    linear_combination (1-u)*hd + u*he + curve
  linear_combination z*reward + (1-u)*ha + u*hb
