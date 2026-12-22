import AFTD.Prelude

/-!
# lattice_hardy_constant

Topic: quantum_mechanics   Node: 381b6f56f906

Provenance: formalization of a published result. Source: Carlos Lizama, Dimensional transition and spectral instability in lattice Hardy inequalities, arXiv:2610.14950; rainwangphy/aftd-platform issue #6

For a natural number N, the real number defined as the infimum (sInf in ℝ) of the set of real numbers r for which there is a finitely supported function u from the integer lattice Fin N → ℤ to ℝ with u not identically zero and u(0) = 0 such that r is the quotient of A by B. Here A is the sum over all lattice points x and all coordinates j in Fin N of (u(x + e_j) - u(x))^2, where e_j is the j-th standard unit vector, and B is the sum over all lattice points x different from 0 of u(x)^2 divided by the squared Euclidean norm of x, which is the sum over j of x_j^2. This is the sharp constant of the discrete Hardy inequality on ℤ^N.
-/

noncomputable def lattice_hardy_constant (N : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ u : (Fin N → ℤ) →₀ ℝ, u ≠ 0 ∧ u 0 = 0 ∧
    r = (∑' x : Fin N → ℤ, ∑ j : Fin N, (u (x + Pi.single j 1) - u x) ^ 2) /
      (∑' x : Fin N → ℤ, if x = 0 then 0 else (u x) ^ 2 / ∑ j : Fin N, ((x j : ℤ) : ℝ) ^ 2)}
