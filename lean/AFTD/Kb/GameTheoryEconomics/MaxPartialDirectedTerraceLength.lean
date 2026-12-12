import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsPartialDirectedTerrace

/-!
# max_partial_directed_terrace_length

Topic: combinatorial_games   Node: 72e138434e54

Provenance: formalization of a published result. Source: arXiv:2612.15582: Section 2

For a finite group G, the maximum length L(G) of a partial directed terrace is the supremum in ℕ of s.length - 1 over all partial directed terraces s in G starting at the identity.
-/

/-- The maximum length of a partial directed terrace in a finite group. -/
noncomputable def max_partial_directed_terrace_length (G : Type*) [Group G] [Fintype G] : ℕ :=
  sSup { k : ℕ | ∃ s : List G, is_partial_directed_terrace s ∧ s.length - 1 = k }
