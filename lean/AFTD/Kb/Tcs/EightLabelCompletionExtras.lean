import AFTD.Prelude

/-!
# eight_label_completion_extras

Topic: combinatorics   Node: 8467ec595697

Provenance: helper lemma. step towards two_weakly_compatible_circular_completion_exact_maximum

The eleven extra split sides beyond the basic circular completion of Fin 8 that complete it to a 2-weakly compatible family of exactly 60 members.
-/

/-- The 11 extra sides that, added to the basic circular completion on 8 labels, give the exact extremal family of size 60. -/
def eight_label_completion_extras : Finset (Finset (Fin 8)) := {({2,4,5,6,7} : Finset (Fin 8)), {1,3,5,6,7}, {3,5,6,7}, {4,5,7}, {1,2,3,5,7},
   {1,3,5,7}, {3,5,7}, {3,5,6}, {1,2,3,7}, {1,3,7}, {1,2,7}}
