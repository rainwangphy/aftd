import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteMatchingIsPerfect
import AFTD.Kb.Tcs.BipartiteMatchingIsAlternatingCycle

/-!
# BipartiteMatchingLabeledCycles

Topic: combinatorics   Node: bcebcedee678

Provenance: formalization of a published result. Source: arXiv:2612.20852 Section 2

The type of pairs of perfect matchings (P, Q) of a bipartite graph G on U ⊕ V together with a function assigning a label in Fin 3 to each alternating cycle (connected component of degree 2) of symmDiff P.1 Q.1.
-/

/-- The type of pairs of perfect matchings with each alternating cycle 3-labeled. -/
abbrev BipartiteMatchingLabeledCycles {U V : Type*} (G : SimpleGraph (U ⊕ V)) : Type _ := Σ (P : { P : SimpleGraph (U ⊕ V) // bipartite_matching_is_perfect G P })
    (Q : { Q : SimpleGraph (U ⊕ V) // bipartite_matching_is_perfect G Q }),
    ({ C : (symmDiff P.1 Q.1).ConnectedComponent // bipartite_matching_is_alternating_cycle P.1 Q.1 C } → Fin 3)
