import AFTD.Prelude
import AFTD.Kb.Tcs.HasCyclicProfileRace

/-!
# min_cyclic_profile_word_length

Topic: combinatorics   Node: e4e333995d01

Provenance: formalization of a published result. Source: scout/2612-33153-which-coins-admit-cyclic-races.md:113

The minimum common word length N_m, defined as the infimum (sInf) of the set of natural numbers n such that has_cyclic_profile_race m n holds.
-/

/-- The minimum common word length N_m for a cycle of m distinct autocorrelation profiles. -/
noncomputable def min_cyclic_profile_word_length (m : ℕ) : ℕ :=
  sInf {n : ℕ | has_cyclic_profile_race m n}
