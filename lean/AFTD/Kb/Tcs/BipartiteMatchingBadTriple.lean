import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteMatchingIsPerfect
import AFTD.Kb.Tcs.BipartiteMatchingIsBadTriple

/-!
# BipartiteMatchingBadTriple

Topic: combinatorics   Node: b53a221ac13a

Provenance: formalization of a published result. Source: arXiv:2612.20852 Section 2

The type of ordered bad triples of perfect matchings of a bipartite graph G on U ⊕ V.
-/

/-- The type of ordered bad triples of perfect matchings in G. -/
abbrev BipartiteMatchingBadTriple {U V : Type*} (G : SimpleGraph (U ⊕ V)) : Type _ := { T : SimpleGraph (U ⊕ V) × SimpleGraph (U ⊕ V) × SimpleGraph (U ⊕ V) //
    bipartite_matching_is_perfect G T.1 ∧
    bipartite_matching_is_perfect G T.2.1 ∧
    bipartite_matching_is_perfect G T.2.2 ∧
    bipartite_matching_is_bad_triple T.1 T.2.1 T.2.2 }
