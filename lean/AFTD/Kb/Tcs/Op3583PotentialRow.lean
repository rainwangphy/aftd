import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583RadialTerm

/-!
# op3583_potential_row

Topic: combinatorics   Node: 500c55cf072d

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

The row at s evaluated at r uses the constant s^(2p) and (rs)^p times each angular value w_j weighted by the radial ratio, for indices j from zero to p−1.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

noncomputable def op3583_potential_row (d : ℝ) (p : ℕ) (w : ℕ → ℝ) (r s : ℝ) : ℝ :=
  (s^p)^2 + (r*s)^p * ∑ j ∈ range p,
    op3583_radial_term d p j ((r+r⁻¹)/2) / op3583_radial_term d p j ((s+s⁻¹)/2) * w j
