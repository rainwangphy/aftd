import AFTD.Prelude
import AFTD.Kb.Tcs.NormalMomentFunctionalHermiteOrthogonality
import AFTD.Kb.Tcs.NormalMomentFunctionalHermiteTest

/-!
# normal_moment_functional_hermite_norm

Topic: online_algorithms   Node: fff9482d5f37

Provenance: helper lemma. Root and positive-weight quadrature bridge for OP-3053; the normal-moment integration-by-parts recurrence.

A real linear functional on polynomials that sends 1 to 1 and satisfies the normal integration-by-parts identity sends the square of the nth probabilists’ Hermite polynomial to n factorial.
-/

open Polynomial

theorem normal_moment_functional_hermite_norm
    (L : Polynomial ℝ →ₗ[ℝ] ℝ)
    (hL : ∀ P : Polynomial ℝ, L (Polynomial.X * P) = L P.derivative)
    (h1 : L 1 = 1) (n : ℕ) :
    L (((Polynomial.hermite n).map (Int.castRingHom ℝ)) ^ 2) = (n.factorial : ℝ) := by
  let H : Polynomial ℝ := (Polynomial.hermite n).map (Int.castRingHom ℝ)
  have hmon : H.Monic := (Polynomial.hermite_monic n).map (Int.castRingHom ℝ)
  have hdeg : H.natDegree = n := by
    dsimp only [H]
    rw [(Polynomial.hermite_monic n).natDegree_map]
    exact Polynomial.natDegree_hermite
  have hcoeff : H.coeff n = 1 := by
    rw [← hdeg, Polynomial.coeff_natDegree]
    exact hmon
  have hd : (Polynomial.derivative^[n] H).natDegree ≤ 0 := by
    have h := Polynomial.natDegree_iterate_derivative H n
    rw [hdeg, Nat.sub_self] at h
    exact h
  have hiter : Polynomial.derivative^[n] H = Polynomial.C (n.factorial : ℝ) := by
    rw [Polynomial.eq_C_of_natDegree_le_zero hd, Polynomial.coeff_iterate_derivative]
    simp [hcoeff, Nat.descFactorial_self]
  have hC (r : ℝ) : L (Polynomial.C r) = r := by
    have hc : Polynomial.C r = r • (1 : Polynomial ℝ) := by simp [Algebra.smul_def]
    rw [hc, map_smul, h1, smul_eq_mul, mul_one]
  have h := normal_moment_functional_hermite_test L hL n H
  change L (H*H) = L (Polynomial.derivative^[n] H) at h
  rw [hiter, hC] at h
  change L (H^2) = _
  simpa [pow_two] using h
