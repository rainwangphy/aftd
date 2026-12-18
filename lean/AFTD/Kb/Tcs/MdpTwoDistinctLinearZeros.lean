import AFTD.Prelude

/-!
# mdp_two_distinct_linear_zeros

Topic: information   Node: 0d12c55e6bd7

Provenance: helper lemma. arXiv:2612.26570, Theorem V.3. Supporting step in the two-row maximum distance profile construction.

If the affine polynomial a+bX over a field vanishes at two distinct arguments then both coefficients vanish.
-/

theorem mdp_two_distinct_linear_zeros {K : Type*} [Field K]
    {a b x y : K} (hne : x ≠ y) (hx : a + b*x = 0) (hy : a + b*y = 0) :
    a = 0 ∧ b = 0 := by
  have hb : b = 0 := (mul_eq_zero.mp (show b * (x-y) = 0 by linear_combination hx - hy)).resolve_right
    (sub_ne_zero.mpr hne)
  exact ⟨by simpa [hb] using hx,hb⟩
