import AFTD.Prelude

/-!
# counterexample_committee_abd

Topic: social_choice   Node: 74d6b673047a

Provenance: formalization of a published result. Source: arXiv:2612.37812 Proof 5.18

The committee {0, 1, 3} of type Finset (Fin 4).
-/

/-- The committee {0, 1, 3} corresponding to {a, b, d}. -/
def counterexample_committee_abd : Finset (Fin 4) := {0, 1, 3}
