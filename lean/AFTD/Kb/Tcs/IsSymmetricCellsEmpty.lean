import AFTD.Prelude
import AFTD.Kb.Tcs.IsSymmetricCells

/-!
# is_symmetric_cells_empty

Topic: combinatorics   Node: d4435d7c2e65

Provenance: helper lemma. arXiv:2612.50637 Section 1

The empty set of cells is symmetric.
-/

/-- Sanity lemma: the empty set of cells is symmetric. -/
theorem is_symmetric_cells_empty {α : Type*} :
    is_symmetric_cells (∅ : Finset (α × α)) := by
  simp [is_symmetric_cells]
