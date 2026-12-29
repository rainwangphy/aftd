import AFTD.Prelude
import AFTD.Kb.Tcs.CoverageStatus

/-!
# IsStatusRow

Topic: online_algorithms   Node: bf39fcee4237

Provenance: formalization of a published result. Source: arXiv:2612.35875, Section 4, p. 7

A list of coverage statuses is a status row if every supported column is adjacent to at least one covered column, and no quiet column is adjacent to any covered column.
-/

/-- Predicate for whether a word of coverage statuses forms a valid status row. -/
def IsStatusRow (X : List CoverageStatus) : Prop :=
  ∀ (i : ℕ) (hi : i < X.length),
    (X[i]'hi = CoverageStatus.S →
      (∃ j, (j + 1 = i ∨ i + 1 = j) ∧ ∃ hj : j < X.length, X[j]'hj = CoverageStatus.C)) ∧
    (X[i]'hi = CoverageStatus.Q →
      ∀ j, (j + 1 = i ∨ i + 1 = j) → ∀ hj : j < X.length, X[j]'hj ≠ CoverageStatus.C)
