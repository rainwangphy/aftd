import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ThreeSidedMatching

/-!
# three_sided_matching_man_of

Topic: matching_markets   Node: 7b42813b344e

Provenance: formalization of a published result. Source: arXiv:2612.06382 Section 1

In a three-sided matching M on α, the man matched with dog d is the unique man whose triple contains d, given by M.woman_of.symm (M.dog_of.symm d).
-/

/-- The man partner of a dog in a three-sided matching. -/
def three_sided_matching_man_of {α : Type*} (M : ThreeSidedMatching α) (d : α) : α := M.woman_of.symm (M.dog_of.symm d)
