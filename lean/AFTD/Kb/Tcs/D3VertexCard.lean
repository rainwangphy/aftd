import AFTD.Prelude
import AFTD.Kb.Tcs.D3Vertex

/-!
# d3_vertex_card

Topic: graphs   Node: 61a49bb4678a

Provenance: helper lemma. arXiv:2612.05704 Section 3.1

The vertex set D3Vertex p has cardinality 2p + 10 for any p ≥ 1.
-/

/-- Order of D_3(T, p) is 2p + 10 -/
theorem d3_vertex_card (p : ℕ) (hp : 1 ≤ p) : Fintype.card (D3Vertex p) = 2 * p + 10 := by
  rw [← Fintype.card_congr (D3Vertex.proxyTypeEquiv p)]
  simp [Fintype.card_sum, Fintype.card_fin]
  omega
