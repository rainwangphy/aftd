import AFTD.Prelude
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial

/-!
# spherical_zonal_series

Topic: combinatorics   Node: 7690f1184e09

Provenance: original. Related work: AFTD follow-up to OP-3583. Khandhawit arXiv:2612.17520 §4.4 and Salmon arXiv:2612.00830 §2 motivate the new coupled polynomial conditions. Jacobi parameters use the existing shifted_jacobi_polynomial convention.

For natural d,m, a real sequence b indexed by the natural numbers and real z, put a=((d:ℝ)−3)/2. Sum over k=0,...,m the quantity b(k) times the value of shifted_jacobi_polynomial k a a at (1+z)/2 divided by its value at 1. Division is total in ℝ. For d≥2 these are the spherical zonal polynomials normalized at 1.
-/

noncomputable def spherical_zonal_series (d m : ℕ) (b : ℕ → ℝ) (z : ℝ) : ℝ :=
  let a := ((d : ℝ) - 3) / 2
  ∑ k ∈ Finset.range (m+1), b k *
    ((shifted_jacobi_polynomial k a a).eval ((1+z)/2) /
     (shifted_jacobi_polynomial k a a).eval 1)
