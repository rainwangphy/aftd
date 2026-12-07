import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ThreeSidedCyclicMarket
import AFTD.Kb.GameTheoryEconomics.ThreeSidedMatching
import AFTD.Kb.GameTheoryEconomics.ThreeSidedMatchingManOf

/-!
# is_blocking_triple

Topic: matching_markets   Node: bb8fb6bb2e4f

Provenance: formalization of a published result. Source: arXiv:2612.06382 Section 1

In a three-sided cyclic market I on α and a matching M, a triple (m, w, d) blocks M if man m strictly prefers woman w to his assigned partner M.woman_of m under (I.pref_m m).lt, woman w strictly prefers dog d to her assigned partner M.dog_of w under (I.pref_w w).lt, and dog d strictly prefers man m to its assigned partner three_sided_matching_man_of M d under (I.pref_d d).lt.
-/

/-- A triple (m, w, d) blocks a matching M in market I if all three strictly prefer each other to their partners. -/
def is_blocking_triple {α : Type*} (I : ThreeSidedCyclicMarket α)
    (M : ThreeSidedMatching α) (m w d : α) : Prop := (I.pref_m m).lt (M.woman_of m) w ∧
  (I.pref_w w).lt (M.dog_of w) d ∧
  (I.pref_d d).lt (three_sided_matching_man_of M d) m
