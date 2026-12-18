import AFTD.Prelude
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherFirstIterateIffCubic
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas

/-!
# spherical_zonal_term_jacobi_eigen

Topic: combinatorics   Node: c9930d4091b1

Provenance: helper lemma. step towards constant_distance_potential_linear_programming_bound

The unnormalized kth zonal Jacobi polynomial (parameters a = (d−3)/2) is an eigenfunction of the Jacobi differential operator L at parameters c = (d−1)/2 with eigenvalue −k(k+d−2).
-/

/-- Jacobi eigenvalue identity for the shifted powers in the zonal parameters. -/
theorem spherical_zonal_term_jacobi_eigen (d k : ℕ) (hd : 2 ≤ d) :
    let a := ((d : ℝ) - 3) / 2
    let c := ((d : ℝ) - 1) / 2
    JF.L c c (shifted_jacobi_polynomial k a a) =
      - Polynomial.C ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 2)) *
        shifted_jacobi_polynomial k a a := by
  intro a c
  have h := JacobiFirstIterate.jacobi_ode k a a
  rw [show a+1=c by unfold a c; ring, show (k:ℝ)+c+c-1=k+d-2 by unfold c; ring] at h
  exact (eq_neg_of_add_eq_zero_left h).trans (neg_mul _ _).symm
