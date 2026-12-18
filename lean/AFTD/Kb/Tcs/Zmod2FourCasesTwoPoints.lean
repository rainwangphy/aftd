import AFTD.Prelude

/-!
# zmod2_four_cases_two_points

Topic: circuits   Node: 9ce363df96b2

Provenance: helper lemma. arXiv:2612.22834 Lemma 3.4

For any two pairs $(u_1, v_1), (u_2, v_2) \in (\mathbb{F}_2)^2$, at least one of the following holds: $u_1 = u_2$, or $v_1 = v_2$, or ($u_1 = v_1$ and $u_2 = v_2$), or ($u_1 + v_1 = 1$ and $u_2 + v_2 = 1$).
-/

/-- Every pair of points in (ZMod 2)^2 satisfies at least one of four affine alignment conditions. -/
lemma zmod2_four_cases_two_points (u1 v1 u2 v2 : ZMod 2) :
    (u1 = u2) ∨
    (v1 = v2) ∨
    (u1 = v1 ∧ u2 = v2) ∨
    (u1 + v1 = 1 ∧ u2 + v2 = 1) := by
  classical
  revert u1 v1 u2 v2
  decide
