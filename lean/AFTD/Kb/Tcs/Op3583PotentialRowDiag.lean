import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583PotentialRow
import AFTD.Kb.Tcs.Op3583RadialTermPos
import AFTD.Kb.Tcs.Op3583RadialTerm

/-!
# op3583_potential_row_diag

Topic: combinatorics   Node: 61cc1ff455f8

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

At a common positive radius r the row is r^(2p) times the sum of all angular values including the final one.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_potential_row_diag {d : ℝ} (hd : 2 ≤ d) (p : ℕ) {w : ℕ → ℝ}
    (hw : w p = 1) {r : ℝ} (hr : 0 < r) :
    op3583_potential_row d p w r r = (r^p)^2 * ∑ j ∈ range (p+1), w j := by
  have ht : 1 ≤ (r+r⁻¹)/2 := by field_simp; nlinarith [sq_nonneg (r-1)]
  have he (j : ℕ) (hj : j ∈ range p) :
      op3583_radial_term d p j ((r+r⁻¹)/2) / op3583_radial_term d p j ((r+r⁻¹)/2) * w j = w j :=
    by rw [div_self (op3583_radial_term_pos hd (mem_range.mp hj).le ht).ne',one_mul]
  unfold op3583_potential_row
  rw [sum_congr rfl he,sum_range_succ,hw,mul_pow]
  ring
