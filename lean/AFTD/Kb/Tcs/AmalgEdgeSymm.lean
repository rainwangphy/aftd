import AFTD.Prelude
import AFTD.Kb.Tcs.AmalgEdge
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.AmalgamColor
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# amalg_edge_symm

Topic: combinatorics   Node: 4ee68d923460

Provenance: helper lemma. arXiv:2611.30718 Definition 2.1

The amalgamation edge coloring function is symmetric: for any grid points p and q in X × Y, amalg_edge c d p q = amalg_edge c d q p.
-/

lemma amalg_edge_symm_lt_iff_not_lt {α : Type*} [LinearOrder α] {a b : α} (h : a ≠ b) :
    b < a ↔ ¬(a < b) := by
  constructor
  · intro hba hab; exact lt_asymm hab hba
  · intro hnot
    rcases lt_or_gt_of_ne h with ha | hb
    · contradiction
    · exact hb

/-- Symmetry of the amalgamation edge coloring. -/
theorem amalg_edge_symm {X Y α β : Type*} [LinearOrder X] [LinearOrder Y]
    (c : Sym2 X → α) (d : Sym2 Y → β) (p q : X × Y) :
    amalg_edge c d p q = amalg_edge c d q p := by
  dsimp only [amalg_edge]
  split_ifs <;> try (first | contradiction | (simp only [eq_comm] at *; contradiction))
  · rfl
  · rw [Sym2.eq_swap]
  · rw [Sym2.eq_swap]
  · rw [Sym2.eq_swap (a := p.1), Sym2.eq_swap (a := p.2)]
    congr 1
    rw [decide_eq_decide]
    rw [amalg_edge_symm_lt_iff_not_lt ‹p.1 ≠ q.1›, amalg_edge_symm_lt_iff_not_lt ‹p.2 ≠ q.2›]
    exact not_iff_not.symm
