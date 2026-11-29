import AFTD.Prelude
import AFTD.Kb.Tcs.HyperplaneSections
import AFTD.Kb.Tcs.BetaCount

/-!
# max_beta_flats

Topic: combinatorics   Node: b64bc15dd7cb

Provenance: formalization of a published result. Source: arXiv:2611.30333 Problem 8.2

The maximum number of beta-flats across all hyperplane sections in (Fin 6 → ZMod 2), defined as Finset.sup hyperplane_sections beta_count.
-/

open Classical in
/-- The maximum number of beta-flats contained in any binary hyperplane section on (Fin 6 → ZMod 2). -/
noncomputable def max_beta_flats : ℕ := Finset.sup hyperplane_sections beta_count
