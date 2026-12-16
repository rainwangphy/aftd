import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteMatchingIsPerfect
import AFTD.Kb.Tcs.BipartiteMatchingIsBadTriple

/-!
# bipartite_matching_is_bad_triple_self

Topic: combinatorics   Node: 602e62c077f8

Provenance: formalization of a published result. Source: arXiv:2612.20852 Section 2

For any perfect matching P of a bipartite graph G on U ⊕ V, the triple (P, P, P) is a bad triple.
-/

/-- The diagonal triple (P, P, P) of any perfect matching is bad. -/
lemma bipartite_matching_is_bad_triple_self {U V : Type*} (G P : SimpleGraph (U ⊕ V))
    (hP : bipartite_matching_is_perfect G P) :
    bipartite_matching_is_bad_triple (U := U) (V := V) P P P := by
  intro u
  rcases Set.ncard_eq_one.mp (hP.2 (Sum.inl u)) with ⟨w, hw⟩
  have hw' : w ∈ P.neighborSet (Sum.inl u) := hw ▸ Set.mem_singleton w
  exact Or.inl ⟨w, hw', hw'⟩
