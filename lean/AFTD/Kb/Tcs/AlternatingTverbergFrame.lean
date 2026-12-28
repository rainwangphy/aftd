import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_frame

Topic: combinatorics   Node: eb929abdf396

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1 and Section 3. Barycentric form of the affine separation criterion, for joining failures.

A rank-k certificate of failure on n positions with at most t deletions. Its ordered columns have coordinate sum one, all ordered maximal minors have one weak sign, and at least one is nonzero. Linear tests summing to zero are strictly positive at the surviving entries of their own residue classes.
-/

/-- A rank-k certificate of failure on n positions with at most t deletions. Its ordered columns have coordinate sum one, all ordered maximal minors have one weak sign, and at least one is nonzero. Linear tests summing to zero are strictly positive at the surviving entries of their own residue classes. -/
def alternating_tverberg_frame (r k t n : ℕ) : Prop :=
  ∃ (X : Fin n → Fin k → ℝ) (s : ℝ) (A : Fin r → Fin k → ℝ) (Y : Finset (Fin n)),
    (∀ j, ∑ i, X j i = 1) ∧
    (∀ f : Fin k → Fin n, StrictMono f → 0 ≤ s * Matrix.det (fun i j => X (f j) i)) ∧
    (∃ f : Fin k → Fin n, StrictMono f ∧ 0 < s * Matrix.det (fun i j => X (f j) i)) ∧
    (∀ i, ∑ l, A l i = 0) ∧ Y.card ≤ t ∧
    ∀ (j : Fin n) (l : Fin r), j.val % r = l.val → j ∉ Y → 0 < ∑ i, A l i * X j i
