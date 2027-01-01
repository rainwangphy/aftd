import AFTD.Prelude
import AFTD.Kb.Tcs.F3MaxLines
import AFTD.Kb.Tcs.F3MaxLinesOneExtra

/-!
# f3_line_dimension_one_extra

Topic: combinatorics   Node: f65dc6d1f743

Provenance: helper lemma. Counting step for OP-4857, arXiv:2612.49715, Conjecture 1.1.

For d ≥ 3 and n ≥ the ceiling of log base three of 3^d+1, the maximal line count for 3^d+1 points agrees in dimension n and in that ceiling dimension.
-/

theorem f3_line_dimension_one_extra (d n : ℕ) (hd : 3 ≤ d)
    (hn : Nat.clog 3 (3^d+1) ≤ n) :
    f3_max_lines n (3^d+1) = f3_max_lines (Nat.clog 3 (3^d+1)) (3^d+1) := by
  have h : d < Nat.clog 3 (3^d+1) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 3)).mpr (Nat.lt_succ_self _)
  have h₁ := f3_max_lines_one_extra hd (h.trans_le hn)
  have h₂ := f3_max_lines_one_extra hd h
  omega
