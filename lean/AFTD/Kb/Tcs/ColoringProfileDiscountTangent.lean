import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileRationalDiscount

/-!
# coloring_profile_discount_tangent

Topic: information   Node: fa98db400bd4

Provenance: helper lemma. Eliminating total residual activity from the sufficient price test for coloring_profile_shared_budget, toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

For x,q in [0,5] the tangent at q to the reciprocal of the degree-five rational discount, evaluated at x and multiplied by the discount at x, is at most one.
-/

namespace ColoringTilt

noncomputable def num (v : ℝ) := 30240+840*v^2+2*v^4

noncomputable def slope (q : ℝ) :=
  (ColoringRational.Q q * num q - ColoringRational.P q * (1680*q+8*q^3)) / (num q)^2

noncomputable def line (q x : ℝ) := ColoringRational.P q / num q + slope q * (x-q)

lemma residual {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx5 : x ≤ 5) (hy5 : y ≤ 5) :
    0 ≤ x^3*(-73920*y^5 - 6773760*y^3 - 304819200*y) +
      x^2*(-36960*y^6 + 10442880*y^4 + 965260800*y^2 + 25604812800) +
      x*(-3386880*y^5 - 609638400*y^3 - 76814438400*y) -
      1693440*y^6 + 254016000*y^4 + 12802406400*y^2 + 2304433152000 := by
  have hn : x^3*(73920*y^5+6773760*y^3+304819200*y) +
      x^2*(36960*y^6) + x*(3386880*y^5+609638400*y^3+52814438400*y) + 1693440*y^6 ≤
      (5 : ℝ)^3*(73920*5^5+6773760*5^3+304819200*5) +
      5^2*(36960*5^6) + 5*(3386880*5^5+609638400*5^3+52814438400*5) + 1693440*5^6 := by
    gcongr
  linarith only [hn, sq_nonneg (x-y), sq_nonneg x, sq_nonneg y,
    show 0 ≤ x^2*y^4 by positivity,show 0 ≤ x^2*y^2 by positivity,show 0 ≤ y^4 by positivity]

end ColoringTilt

theorem coloring_profile_discount_tangent {x q : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 5) (hq : 0 ≤ q) (hq' : q ≤ 5) :
    ColoringTilt.line q x * ColoringRational.upper x ≤ 1 := by
  have he := mul_nonneg (sq_nonneg (x-q)) (ColoringTilt.residual hx hq hx' hq')
  have hn : 0 < ColoringTilt.num q := by unfold ColoringTilt.num; positivity
  rw [ColoringRational.upper,max_eq_left hx,← mul_div_assoc, div_le_iff₀ (ColoringRational.pp hx),one_mul]
  unfold ColoringTilt.line ColoringTilt.slope
  field_simp
  unfold ColoringTilt.num ColoringRational.P ColoringRational.Q
  linarith only [he]
