import AFTD.Prelude
import AFTD.Kb.Tcs.Order

/-!
# sharp_bipartite_cubic_side_edge_count_eq

Topic: graphs   Node: c8573f79bf02

Provenance: helper lemma. scout/2611-26556-edge-cuts-of-bounded-degree-in-sparse-graphs.md

For a bipartite simple graph G on H ⊕ L with parts H and L such that every vertex in L has degree 3, the condition 2 * |L| = 5 * (|H| - 1) is equivalent to 7 * |E(G)| = 15 * (|V(G)| - 1).
-/

open scoped Classical in
/-- Equivalence of the sharp vertex relation 2|L| = 5(|H|-1) and the edge bound 7|E| = 15(|V|-1) for cubic side L. -/
theorem sharp_bipartite_cubic_side_edge_count_eq
    {H L : Type*} [Fintype H] [Fintype L] [DecidableEq H] [DecidableEq L]
    (G : SimpleGraph (H ⊕ L)) (hG : G ≤ completeBipartiteGraph H L)
    (hL_deg : ∀ l : L, G.degree (Sum.inr l) = 3) :
    2 * Fintype.card L = 5 * (Fintype.card H - 1) ↔
      7 * G.edgeFinset.card = 15 * (Fintype.card (H ⊕ L) - 1) := by
  classical
  have hBip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
    constructor
    · rw [Set.disjoint_left]
      intro x hx hx'
      rw [Set.range_inl] at hx
      rw [Set.range_inr] at hx'
      simp only [Set.mem_ofPred_eq] at hx hx'
      cases x <;> simp at hx hx'
    · intro v w hvw
      have h := hG hvw
      rw [completeBipartiteGraph] at h
      cases v with
      | inl vh =>
        cases w with
        | inl wh => simp at h
        | inr wl => left; exact ⟨by simp, by simp⟩
      | inr vl =>
        cases w with
        | inl wh => right; exact ⟨by simp, by simp⟩
        | inr wl => simp at h
  let sl : Finset (H ⊕ L) := Finset.univ.image Sum.inl
  let tr : Finset (H ⊕ L) := Finset.univ.image Sum.inr
  have hBip' : G.IsBipartiteWith (↑sl : Set (H ⊕ L)) (↑tr : Set (H ⊕ L)) := by
    simpa [sl, tr] using hBip
  have hsum := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' hBip'
  have hEdge : G.edgeFinset.card = 3 * Fintype.card L := by
    rw [← hsum]
    rw [show tr = Finset.univ.image Sum.inr by rfl]
    rw [Finset.sum_image]
    · simp [hL_deg, mul_comm]
    · intro x _ y _ hxy
      exact Sum.inr_injective hxy
  rw [hEdge]
  simp only [Fintype.card_sum]
  omega
