import AFTD.Prelude

/-!
# rich_lines_other_line_bound

Topic: combinatorics   Node: 0fd77f9079af

Provenance: helper lemma. arXiv:2612.44130, Section 3.3

For every integer n ≥ 10, 2(n + 3)/3 + 1 ≤ n.
-/

/-- For n ≥ 10, any line other than the 3n + 6 rich lines contains at most 2(n + 3)/3 + 1 ≤ n points. -/
theorem rich_lines_other_line_bound (n : ℕ) (hn : 10 ≤ n) :
    2 * (n + 3) / 3 + 1 ≤ n := by
  omega
