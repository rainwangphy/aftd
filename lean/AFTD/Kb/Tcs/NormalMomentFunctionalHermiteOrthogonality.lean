import AFTD.Prelude
import AFTD.Kb.Tcs.NormalMomentFunctionalHermiteTest

/-!
# normal_moment_functional_hermite_orthogonality

Topic: online_algorithms   Node: 9d99ca4dce8d

Provenance: helper lemma. OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

A polynomial of degree less than n is orthogonal to the nth probabilists’ Hermite polynomial for every linear functional satisfying the normal integration by parts identity.
-/

open Finset Polynomial

theorem normal_moment_functional_hermite_orthogonality
    (L : Polynomial ℝ →ₗ[ℝ] ℝ) (hL : ∀ P : Polynomial ℝ,L (X*P)=L P.derivative)
    (n : ℕ) (P : Polynomial ℝ) (hp : P.natDegree<n) :
    L (((hermite n).map (Int.castRingHom ℝ))*P)=0 := by
  rw [normal_moment_functional_hermite_test L hL,iterate_derivative_eq_zero hp,map_zero]
