import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsFactorable

/-!
# simple_graph_factors_disjoint

Topic: graphs   Node: 575b64da0208

Provenance: formalization of a published result. Source: arXiv:2612.17585, Proof of Lemma 2

If finite simple graphs $H$ and $K$ factor a simple graph $G$ via $A(G) = A(H) A(K)$ (with real adjacency matrices), then $H$ and $K$ are edge-disjoint: no pair of vertices is adjacent in both $H$ and $K$.
-/

open scoped Classical in
/-- Factors in a matrix-product factorization share no edges. -/
theorem simple_graph_factors_disjoint {V : Type*} [Fintype V]
    (G H K : SimpleGraph V) (h : G.adjMatrix ℝ = H.adjMatrix ℝ * K.adjMatrix ℝ) (u v : V) :
    ¬ (H.Adj u v ∧ K.Adj u v) := by
  intro huv
  have hdiag : (G.adjMatrix ℝ) u u = ((H.adjMatrix ℝ) * (K.adjMatrix ℝ)) u u := by
    rw [h]
  rw [Matrix.mul_apply] at hdiag
  have hGdiag : (G.adjMatrix ℝ) u u = 0 := by
    rw [SimpleGraph.adjMatrix_apply]
    simp
  have hsum : (∑ w, (H.adjMatrix ℝ) u w * (K.adjMatrix ℝ) w u) = 0 := by
    rw [← hdiag, hGdiag]
  have hnonneg : ∀ w ∈ (Finset.univ : Finset V),
      0 ≤ (H.adjMatrix ℝ) u w * (K.adjMatrix ℝ) w u := by
    intro w _
    rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  have hterm : (H.adjMatrix ℝ) u v * (K.adjMatrix ℝ) v u = 1 := by
    rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    simp [huv.1, huv.2.symm]
  have hle := Finset.single_le_sum hnonneg (Finset.mem_univ v)
  rw [hterm, hsum] at hle
  norm_num at hle
