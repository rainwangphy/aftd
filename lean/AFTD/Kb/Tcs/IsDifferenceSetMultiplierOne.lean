import AFTD.Prelude
import AFTD.Kb.Tcs.IsDifferenceSetMultiplier

/-!
# is_difference_set_multiplier_one

Topic: combinatorics   Node: 11bd6bf7c8e5

Provenance: helper lemma. folklore

For any subset D of a finite additive abelian group G, 1 is a multiplier of D.
-/

open Classical in
/-- The integer 1 is a multiplier of any subset in a finite abelian group. -/
theorem is_difference_set_multiplier_one {G : Type*} [AddCommGroup G] [Fintype G]
    (D : Finset G) :
    is_difference_set_multiplier D 1 := by
  refine ⟨Nat.coprime_one_left _, 0, ?_⟩
  simp
