import AFTD.Prelude
import AFTD.Kb.Tcs.IsPlanarRichLine

/-!
# not_is_planar_rich_line_empty

Topic: combinatorics   Node: 77ca99bbc732

Provenance: helper lemma. arXiv:2612.44130, Section 1.1

For any natural number n ≥ 1 and any affine subspace L of ℝ × ℝ, the empty point set in ℝ × ℝ does not satisfy is_planar_rich_line ∅ n L.
-/

/-- The empty point set in ℝ × ℝ has no n-rich lines for n ≥ 1. -/
theorem not_is_planar_rich_line_empty (n : ℕ) (hn : 1 ≤ n) (L : AffineSubspace ℝ (ℝ × ℝ)) : ¬ is_planar_rich_line ∅ n L := by
  intro h
  rw [is_planar_rich_line] at h
  have h2 := h.2
  simp only [Finset.filter_empty, Finset.card_empty] at h2
  omega
