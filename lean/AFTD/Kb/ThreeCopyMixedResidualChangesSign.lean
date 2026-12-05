import AFTD.Prelude

/-!
# three_copy_mixed_residual_changes_sign

Topic: algebra   Node: e291c88bcbdd

Provenance: helper lemma. Arithmetic of a three-copy nearest-layer signal related to arXiv:2612.02091v1, Conjecture 4.4.

The displayed rational bivariate polynomial takes opposite signs at the two rational points (2,2) and (8/7,8/7).
-/

def threeCopyMixedResidual (z w : ℚ) : ℚ :=
  -2*w^8*z^2*(w+1)*
    (w^6*z^6 - w^6*z^5 + w^5*z^7 + w^5*z^6 - w^5*z^4 - w^5*z^3 +
     2*w^4*z^6 - w^4*z^4 - w^4*z^3 + w^3*z^6 - w^3*z^4 - w^3*z^3 +
     w^3*z - w^2*z^4 - w^2*z^3 + 2*w^2*z - 2*w*z^5 - w*z^4 -
     w*z^3 + w*z - w + z^2 + z)

theorem three_copy_mixed_residual_changes_sign :
    threeCopyMixedResidual 2 2 < 0 ∧ 0 < threeCopyMixedResidual (8/7) (8/7) := by
  norm_num [threeCopyMixedResidual]
