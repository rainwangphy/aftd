import AFTD.Prelude

/-!
# counterexample_voter_set_b_prime

Topic: social_choice   Node: 44554cbc6006

Provenance: formalization of a published result. Source: arXiv:2612.37812 Proof 5.18

The subelectorate B' consisting of voters {2, 4, 5, 6, 7, 11} in the 12-voter counterexample election.
-/

/-- Voter subset B' of the 12-voter counterexample election. -/
def counterexample_voter_set_b_prime : Finset (Fin 12) := {2, 4, 5, 6, 7, 11}
