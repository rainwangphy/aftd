import AFTD.Prelude
import AFTD.Kb.Tcs.BetaFlats

/-!
# beta_count

Topic: combinatorics   Node: cec6c499078e

Provenance: formalization of a published result. Source: arXiv:2611.30333 Problem 8.2

The number of beta-flats with respect to K in (Fin 6 → ZMod 2).
-/

open Classical in
/-- The number of beta-flat 5-subspaces with respect to K. -/
noncomputable def beta_count (K : Finset (Submodule (ZMod 2) (Fin 6 → ZMod 2))) : ℕ :=
  (beta_flats K).card
