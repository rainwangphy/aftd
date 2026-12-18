import AFTD.Prelude

/-!
# mdp_three_distinct_cubic_zeros

Topic: information   Node: ee67ce660f4e

Provenance: helper lemma. arXiv:2612.26570, Theorem V.3. Supporting step in the two-row maximum distance profile construction.

If the cubic aX² + b(X³+cX²) + d+eX over a field vanishes at three pairwise distinct points x,y,z, then a+b(c+x+y+z)=0.
-/

theorem mdp_three_distinct_cubic_zeros {K : Type*} [Field K]
    {a b c d e x y z : K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : a*x^2 + b*(x^3+c*x^2) + (d+e*x) = 0)
    (hy : a*y^2 + b*(y^3+c*y^2) + (d+e*y) = 0)
    (hz : a*z^2 + b*(z^3+c*z^2) + (d+e*z) = 0) :
    a + b * (c+x+y+z) = 0 := by
  have div (t : K) (ht : a*t^2 + b*(t^3+c*t^2) + (d+e*t) = 0) (ne : x ≠ t) :
      a*(x+t)+b*(x^2+x*t+t^2+c*(x+t))+e = 0 := by
    apply (mul_eq_zero.mp (show (x-t)*(a*(x+t)+b*(x^2+x*t+t^2+c*(x+t))+e) = 0 by
      linear_combination hx - ht)).resolve_left (sub_ne_zero.mpr ne)
  exact (mul_eq_zero.mp (show (y-z)*(a+b*(c+x+y+z)) = 0 by
    linear_combination div y hy hxy - div z hz hxz)).resolve_left (sub_ne_zero.mpr hyz)
