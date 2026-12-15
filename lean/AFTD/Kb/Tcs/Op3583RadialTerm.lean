import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583RadialRec

/-!
# op3583_radial_term

Topic: combinatorics   Node: 226ced7004ba

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

The monic radial polynomial of index j at potential order p and dimension d, omitting the binomial coefficient.
-/

open Finset Filter Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

noncomputable def op3583_radial_term (d : ℝ) (p j : ℕ) (t : ℝ) : ℝ :=
  (op3583_radial_rec j (2*p+d-3) t).1
