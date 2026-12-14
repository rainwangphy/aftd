import AFTD.Prelude
import AFTD.Kb.Tcs.EightLabelCompletionExtras
import AFTD.Kb.Tcs.CircularCompletionShortLongSides

/-!
# eight_label_middle_extremal

Topic: combinatorics   Node: 22641116a65a

Provenance: helper lemma. step towards two_weakly_compatible_split_system_exact_maximum

The middle-size part of the extremal 8-label family: the members of the explicit 60-member circular-completion core (basic circular completion of Fin 8 plus eight_label_completion_extras) whose cardinality is between 3 and 5, i.e. in the middle range 3 <= |B| <= 8 - 3.
-/

/-- The sides of cardinality 3, 4 or 5 in the explicit 60-member 8-label extremal family; it has 23 members. -/
def eight_label_middle_extremal : Finset (Finset (Fin 8)) := (circular_completion_short_long_sides (⟨0, by omega⟩ : Fin 8) ∪ eight_label_completion_extras).filter
    (fun B => 3 ≤ B.card ∧ B.card ≤ 8 - 3)
