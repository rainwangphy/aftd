import AFTD.Prelude
import AFTD.Kb.Tcs.MdpTwoDistinctLinearZeros
import AFTD.Kb.Tcs.MdpThreeDistinctCubicZeros

/-!
# mdp_four_distinct_cubic_zeros

Topic: information   Node: 0e431b3689d8

Provenance: helper lemma. arXiv:2612.26570, Theorem V.3. Supporting step in the two-row maximum distance profile construction.

If aX²+b(X³+cX²)+d+eX vanishes at four distinct points of a field then a,b,d,e are all zero.
-/

theorem mdp_four_distinct_cubic_zeros {K : Type*} [Field K]
    {a b c d e x y z t : K} (hxy : x ≠ y) (hxz : x ≠ z) (hxt : x ≠ t)
    (hyz : y ≠ z) (hyt : y ≠ t) (hzt : z ≠ t)
    (hx : a*x^2 + b*(x^3+c*x^2) + (d+e*x) = 0)
    (hy : a*y^2 + b*(y^3+c*y^2) + (d+e*y) = 0)
    (hz : a*z^2 + b*(z^3+c*z^2) + (d+e*z) = 0)
    (ht : a*t^2 + b*(t^3+c*t^2) + (d+e*t) = 0) :
    a=0 ∧ b=0 ∧ d=0 ∧ e=0 := by
  obtain ⟨ha,hb⟩ := mdp_two_distinct_linear_zeros
    (show c+x+y+z ≠ c+x+y+t from fun h => hzt (add_left_cancel h))
    (mdp_three_distinct_cubic_zeros hxy hxz hyz hx hy hz)
    (mdp_three_distinct_cubic_zeros hxy hxt hyt hx hy ht)
  exact ⟨ha,hb,mdp_two_distinct_linear_zeros hxy
    (by simpa [ha,hb] using hx) (by simpa [ha,hb] using hy)⟩
