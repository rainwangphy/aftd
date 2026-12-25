import AFTD.Prelude
import AFTD.Kb.Tcs.DifferentialRankSize

/-!
# differential_poset_rank_zero

Topic: combinatorics   Node: ea7d9ef96d89

Provenance: helper lemma. Stanley 1988, Section 1

In a graded poset with a bottom element where minimal elements have minimal grade, the rank size at level 0 is 1.
-/

/-- The 0-th rank of a graded poset with bottom element has size 1. -/
theorem differential_poset_rank_zero (α : Type*) [PartialOrder α] [OrderBot α] [GradeMinOrder ℕ α] :
    differentialRankSize α 0 = 1 := by
  have hbot : grade ℕ (⊥ : α) = 0 := grade_bot
  have huniq : ∀ x : α, grade ℕ x = 0 → x = ⊥ := by
    intro x hx
    have hmin : IsMin (grade ℕ x) := by
      rw [hx]
      exact isMin_bot
    have hmin' : IsMin x := isMin_grade_iff.mp hmin
    exact hmin'.eq_bot
  have : Unique {x : α // grade ℕ x = 0} := {
    default := ⟨⊥, hbot⟩
    uniq := fun ⟨x, hx⟩ => Subtype.ext (huniq x hx)
  }
  exact Nat.card_unique
