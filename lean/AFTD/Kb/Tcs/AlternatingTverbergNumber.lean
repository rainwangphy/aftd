import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergTolerant

/-!
# alternating_tverberg_number

Topic: combinatorics   Node: 679d0697adbb

Provenance: formalization of a published result. Source: scout/2612-40327-alternating-tverberg-partitions-with-tolerance.md:114

The alternating Tverberg number c_t(d,r) is the minimum number of points n such that the alternating partition into r sets of any order-type homogeneous sequence of n points in ℝ^d has tolerance at least t.
-/

/-- The minimum number c_t(d,r) of points guaranteeing tolerance t in an alternating partition into r sets in ℝ^d. -/
noncomputable def alternating_tverberg_number (d r t : ℕ) : ℕ :=
  sInf { n : ℕ | alternating_tverberg_tolerant d r t n }
