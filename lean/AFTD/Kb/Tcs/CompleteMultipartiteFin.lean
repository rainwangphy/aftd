import AFTD.Prelude

/-!
# complete_multipartite_fin

Topic: graphs   Node: 870507734806

Provenance: formalization of a published result. Source: arXiv:2611.38607 Section 5

The complete multipartite graph K_{a_1, ..., a_k} with parts indexed by Fin k having sizes given by a, defined as the complete multipartite graph on the family of sets Fin (a i).
-/

/-- The complete multipartite graph with parts indexed by Fin k having sizes given by a. -/
def complete_multipartite_fin {k : ℕ} (a : Fin k → ℕ) : SimpleGraph (Σ i : Fin k, Fin (a i)) := SimpleGraph.completeMultipartiteGraph (fun i => Fin (a i))
