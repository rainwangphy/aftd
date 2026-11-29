import AFTD.Prelude
import AFTD.Kb.Tcs.IsHyperplaneSection

/-!
# hyperplane_sections

Topic: combinatorics   Node: 654734a45432

Provenance: formalization of a published result. Source: arXiv:2611.30333 Section 7, Observation 7.1

The finset of all hyperplane sections K on the vector space (Fin 6 → ZMod 2) over ZMod 2, defined by filtering Finset.univ with the predicate is_hyperplane_section.
-/

open Classical in
/-- The finset of all hyperplane sections on (Fin 6 → ZMod 2). -/
noncomputable def hyperplane_sections :
    Finset (Finset (Submodule (ZMod 2) (Fin 6 → ZMod 2))) := Finset.univ.filter is_hyperplane_section
