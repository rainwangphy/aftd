import AFTD.Prelude
import AFTD.Kb.Tcs.BookCrossingBound

/-!
# book_crossing_bound_four_values

Topic: graphs   Node: d6874cccd708

Provenance: formalization of a published result. Source: arXiv:2612.44632 Table 1

For four pages (k = 4), the exact values of Z_4(n) for n = 8, 9, 10, 11, 12, 13, 14, 15 are 0, 3, 7, 12, 18, 34, 53, 75 respectively.
-/

/-- Exact values of Z_4(n) for n from 8 to 15. -/
theorem book_crossing_bound_four_values :
    book_crossing_bound 8 4 = 0 ∧
    book_crossing_bound 9 4 = 3 ∧
    book_crossing_bound 10 4 = 7 ∧
    book_crossing_bound 11 4 = 12 ∧
    book_crossing_bound 12 4 = 18 ∧
    book_crossing_bound 13 4 = 34 ∧
    book_crossing_bound 14 4 = 53 ∧
    book_crossing_bound 15 4 = 75 := by
  decide
