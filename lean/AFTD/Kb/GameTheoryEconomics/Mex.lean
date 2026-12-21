import AFTD.Prelude

/-!
# mex

Topic: combinatorial_games   Node: 56ae7609f60f

Provenance: formalization of a published result. Source: arXiv:2612.25516 Section 2

The minimum excluded value (mex) of a set of natural numbers is the least natural number not contained in the set.
-/

/-- Minimum excluded value (mex) of a set of natural numbers. -/
noncomputable def mex (s : Set ℕ) : ℕ := sInf (sᶜ)
