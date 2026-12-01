import AFTD.Prelude
import AFTD.Kb.Tcs.IsShortestDirPath

/-!
# is_shortest_linkage

Topic: algorithms   Node: 34a9e98fb934

Provenance: original. Related work: arXiv:2611.02154, Section 3

An ordered k-tuple of vertex paths P : Fin k → List V is a shortest disjoint linkage for terminal pairs (pairs i) if for each i : Fin k, is_shortest_dir_path adj (P i) (pairs i).1 (pairs i).2 holds, and the vertex lists are pairwise disjoint (for all distinct i j and any vertex v, if v is in P i then v is not in P j).
-/

/-- Predicate stating that an ordered k-tuple of paths is a pairwise vertex-disjoint shortest linkage. -/
def is_shortest_linkage {V : Type*} {k : ℕ} (adj : V → V → Prop)
    (pairs : Fin k → V × V) (P : Fin k → List V) : Prop :=
  (∀ i : Fin k, is_shortest_dir_path adj (P i) (pairs i).1 (pairs i).2) ∧
  (∀ (i j : Fin k), i ≠ j → ∀ v : V, v ∈ P i → v ∉ P j)
