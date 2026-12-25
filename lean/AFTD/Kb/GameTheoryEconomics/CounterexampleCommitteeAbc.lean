import AFTD.Prelude

/-!
# counterexample_committee_abc

Topic: social_choice   Node: 70e9319a8e33

Provenance: formalization of a published result. Source: arXiv:2612.37812 Proof 5.18

The committee {0, 1, 2} of type Finset (Fin 4).
-/

/-- The committee {0, 1, 2} corresponding to {a, b, c}. -/
def counterexample_committee_abc : Finset (Fin 4) := {0, 1, 2}
