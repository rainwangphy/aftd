import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.Op3583LocalMatrixIdentity
import AFTD.Kb.Tcs.Op3583LocalDeterminantCriterion
import AFTD.Kb.Tcs.JacobiFisherOuterIteratesIffCubic
import AFTD.Kb.Tcs.JacobiFisherSecondHalfNonneg

/-!
# op3583_jacobi_sign_of_local_determinants

Topic: combinatorics   Node: b59944494786

Provenance: helper lemma. OP-3583, arXiv:2612.17520, Conjecture 4.3. Specialize the Jacobi iterates from OP-3727 at a=b=(d−1)/2 to build the angular ladder over the sphere.

For any 1/2≤a≤b, the entire Jacobi–Fisher sign assertion at order p follows solely from positivity of the determinants before the right barrier, for steps 3 through p−4. No independent principal minor test is needed. Use jacobi_fisher_outer_iterates_iff_cubic for k≤1 or p≤k+3, jacobi_fisher_second_half_nonneg for k=2 and op3583_local_determinant_criterion otherwise.
-/

open Polynomial Finset in
theorem op3583_jacobi_sign_of_local_determinants (a b : ℝ) (ha : 1/2≤a) (hab : a≤b)
    (p : ℕ) (hp : 2≤p)
    (h : ∀ k : ℕ, 3≤k → k+4≤p → ∀ t : ℝ, 0<t → t<1 →
      JFSphere.barrier a b p k t ≤ 0 →
        0 < (JFSphere.disc (JFSphere.mat a b p k)).eval t) :
    ∀ k ≤ p, ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ (jacobi_fisher_iterate a b p k).eval x := by
  intro k hk x hx
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hcubic : 0 ≤ 2*a^2+2*a*b+4*a-b-1 := by nlinarith
  have houter : ∀ p' : ℕ, 2 ≤ p' → ∀ k' ≤ p', k' ≤ 1 ∨ p' ≤ k' + 3 → ∀ x' ∈ Set.Icc (0:ℝ) 1,
      0 ≤ (jacobi_fisher_iterate a b p' k').eval x' :=
    (jacobi_fisher_outer_iterates_iff_cubic a b ha0 hab).mpr hcubic
  by_cases hk_outer : k ≤ 1 ∨ p ≤ k + 3
  · exact houter p hp k hk hk_outer x hx
  · by_cases hk2 : k = 2
    · subst hk2
      exact jacobi_fisher_second_half_nonneg a b ha hab p hp x hx
    · have hk3 : 3 ≤ k := by omega
      have hk4p : k + 4 ≤ p := by omega
      exact op3583_local_determinant_criterion a b ha hb0 p k hp hk4p (h k hk3 hk4p) x hx
