import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op3583RadialRecOde
import AFTD.Kb.Tcs.Op3583RadialRec

/-!
# op3583_radial_term_pos

Topic: combinatorics   Node: a97f7666afc8

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

The monic radial term is positive for arguments at least one at all indices j ≤ p in dimension at least two.
-/

open Finset Filter Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

theorem op3583_radial_term_pos {d : ℝ} (hd : 2 ≤ d) {p j : ℕ} (hj : j ≤ p)
    {t : ℝ} (ht : 1 ≤ t) : 0 < op3583_radial_term d p j t := by
  have hj' : (j:ℝ) ≤ p := by exact_mod_cast hj
  exact (op3583_radial_rec_ode j (2*p+d-3) (by linarith) t ht).1
