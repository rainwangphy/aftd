import AFTD.Prelude
import AFTD.Kb.Tcs.CompleteMultipartiteFin

/-!
# complete_multipartite_fin_embedding_of_le

Topic: graphs   Node: f1d30c110d97

Provenance: helper lemma. arXiv:2611.38607 Section 5, Proof of Theorem 5.1

If a(i) <= q for every i in Fin k, then the complete multipartite graph with part sizes a embeds as an induced subgraph into the complete equipartite graph with k parts each of size q.
-/

/-- Pointwise inequality of part sizes yields an induced subgraph embedding of complete multipartite graphs. -/
theorem complete_multipartite_fin_embedding_of_le {k : ℕ} (a : Fin k → ℕ) (q : ℕ) (hle : ∀ i, a i ≤ q) : Nonempty (complete_multipartite_fin a ↪g complete_multipartite_fin (fun _ : Fin k => q)) := by
  classical
  let e : (Σ i : Fin k, Fin (a i)) ↪ (Σ _ : Fin k, Fin q) :=
    (Function.Embedding.refl (Fin k)).sigmaMap (fun i => Fin.castLEEmb (hle i))
  refine ⟨RelEmbedding.mk e ?_⟩
  intro x y
  rcases x with ⟨i, x⟩
  rcases y with ⟨j, y⟩
  simp [complete_multipartite_fin, SimpleGraph.completeMultipartiteGraph, e,
    Function.Embedding.sigmaMap, Sigma.map_mk]
