import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583RadialRec

/-!
# op3583_expansion_coefficient

Topic: combinatorics   Node: c7c4384b89d6

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

The radial coefficient of index j is binomial(p,j) times the first component of the monic radial recurrence at parameter 2p+d−3.
-/

open Finset Filter Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

noncomputable def op3583_expansion_coefficient (d : ℝ) (p j : ℕ) (t : ℝ) : ℝ :=
  (p.choose j : ℝ) * (op3583_radial_rec j (2*p+d-3) t).1
