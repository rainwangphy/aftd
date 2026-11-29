import AFTD.Prelude
import AFTD.Kb.Tcs.IsBetaFlat

/-!
# beta_flats

Topic: combinatorics   Node: 955873d4bfe8

Provenance: formalization of a published result. Source: arXiv:2611.30333 Section 3, Definition 3.3

The set of all 5-dimensional subspaces of (Fin 6 → ZMod 2) that are beta-flats with respect to K.
-/

open Classical in
/-- The finset of all beta-flat 5-subspaces of (Fin 6 → ZMod 2) with respect to K. -/
noncomputable def beta_flats (K : Finset (Submodule (ZMod 2) (Fin 6 → ZMod 2))) :
    Finset (Submodule (ZMod 2) (Fin 6 → ZMod 2)) :=
  Finset.univ.filter (fun F => is_beta_flat K F)
