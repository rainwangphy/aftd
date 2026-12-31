import AFTD.Prelude
import AFTD.Kb.Tcs.IsPlanarRichLine

/-!
# has_rich_lines

Topic: combinatorics   Node: 939b723b564c

Provenance: formalization of a published result. Source: arXiv:2612.44130, Section 1.1, Definition 1.1

Given natural numbers n and k, has_rich_lines n k asserts that there exists a finite set S of n² points in ℝ × ℝ and a finite set lines of at least k affine subspaces of ℝ × ℝ such that every L in lines satisfies is_planar_rich_line S n L.
-/

/-- There exists a set S of n² points in ℝ × ℝ admitting at least k lines that each contain at least n points of S. -/
def has_rich_lines (n k : ℕ) : Prop := ∃ (S : Finset (ℝ × ℝ)) (lines : Finset (AffineSubspace ℝ (ℝ × ℝ))), S.card = n ^ 2 ∧ lines.card ≥ k ∧ ∀ L ∈ lines, is_planar_rich_line S n L
