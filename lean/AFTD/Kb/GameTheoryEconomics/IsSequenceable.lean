import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsPartialDirectedTerrace

/-!
# is_sequenceable

Topic: combinatorial_games   Node: be074084ad33

Provenance: formalization of a published result. Source: arXiv:2612.15582: Section 1.1

A finite group G is sequenceable if there exists a partial directed terrace of length equal to the order of the group visiting all group elements.
-/

/-- A finite group is sequenceable if it has a directed terrace visiting all elements. -/
def is_sequenceable (G : Type*) [Group G] [Fintype G] : Prop :=
  ∃ s : List G, is_partial_directed_terrace s ∧ s.length = Fintype.card G
