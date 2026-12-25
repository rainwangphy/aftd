import AFTD.Prelude

/-!
# counterexample_voter_set_a_prime

Topic: social_choice   Node: d64a9eda7e76

Provenance: formalization of a published result. Source: arXiv:2612.37812 Proof 5.18

The subelectorate A' consisting of voters {0, 1, 3, 8, 9, 10} in the 12-voter counterexample election.
-/

/-- Voter subset A' of the 12-voter counterexample election. -/
def counterexample_voter_set_a_prime : Finset (Fin 12) := {0, 1, 3, 8, 9, 10}
