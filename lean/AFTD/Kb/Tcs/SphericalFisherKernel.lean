import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalDesignFisherNumber
import AFTD.Kb.Tcs.JacobiFisherIterate

/-!
# spherical_fisher_kernel

Topic: combinatorics   Node: 464fd9591419

Provenance: original. Related work: AFTD follow-up to OP-3583. Khandhawit arXiv:2612.17520 Appendix B and the discussion of 2026-12-17-op-3583-2 motivate the proposed radial estimate.

For natural d,p and real z put a=((d:ℝ)−1)/2 and B=jacobi_fisher_iterate a a p 0, the initial polynomial. Return the real value spherical_design_fisher_number d p times B evaluated at (1+z)/2 divided by B evaluated at 1, using total real division.
-/

noncomputable def spherical_fisher_kernel (d p : ℕ) (z : ℝ) : ℝ :=
  let a := ((d:ℝ)-1)/2
  let B := jacobi_fisher_iterate a a p 0
  (spherical_design_fisher_number d p : ℝ) * B.eval ((1+z)/2) / B.eval 1
