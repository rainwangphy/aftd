import AFTD.Prelude

/-!
# counterexample_voter_set_a

Topic: social_choice   Node: 55956c926ebf

Provenance: formalization of a published result. Source: arXiv:2612.37812 Proof 5.18

The subelectorate A consisting of voters {0, 1, 3, 6, 7, 10} in the 12-voter counterexample election.
-/

/-- Voter subset A of the 12-voter counterexample election. -/
def counterexample_voter_set_a : Finset (Fin 12) := {0, 1, 3, 6, 7, 10}
