import AFTD.Prelude
import AFTD.Kb.Tcs.FEvenEdges

/-!
# even_subgraph_subtractive_coefficient_ge_one

Topic: graphs   Node: 40ae1457fc66

Provenance: formalization of a published result. Source: arXiv:2611.39564, Section 6

For any real constant c > 0 and any real constant k < 1, there does not exist a universal lower bound f_even_edges G ≥ c * (m - k * n) holding for all finite simple graphs G with decidable adjacency on a finite vertex type V.
-/

open scoped Sym2

private lemma even_subgraph_subtractive_coefficient_ge_one_edge_card_zero {V : Type} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (h : ∀ x y, ¬H.Adj x y) :
    H.edgeFinset.card = 0 := by
  classical
  rw [Finset.card_eq_zero]
  ext e
  simp
  intro he
  induction e using Sym2.ind with
  | h x y =>
    rw [SimpleGraph.mem_edgeSet] at he
    exact h x y he

private lemma even_subgraph_subtractive_coefficient_ge_one_star_zero
    {V : Type} [Fintype V] [DecidableEq V] (r : V) :
    f_even_edges (SimpleGraph.starGraph r) = 0 := by
  classical
  rw [f_even_edges, Finset.sup_eq_zero]
  intro S hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  by_cases hr : r ∈ S
  · by_cases hex : ∃ v, v ∈ S ∧ v ≠ r
    · obtain ⟨v, hv, hvr⟩ := hex
      have hdeg : ((SimpleGraph.starGraph r).induce (↑S : Set V)).degree ⟨v, hv⟩ = 1 := by
        rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
        refine ⟨⟨r, hr⟩, ?_, ?_⟩
        · change (SimpleGraph.induce (↑S : Set V) (SimpleGraph.starGraph r)).Adj ⟨v, hv⟩ ⟨r, hr⟩
          rw [SimpleGraph.induce_adj, SimpleGraph.starGraph_adj]
          exact ⟨hvr, Or.inr rfl⟩
        · intro y hy
          apply Subtype.ext
          change (SimpleGraph.induce (↑S : Set V) (SimpleGraph.starGraph r)).Adj ⟨v, hv⟩ y at hy
          rw [SimpleGraph.induce_adj, SimpleGraph.starGraph_adj] at hy
          rcases hy.2 with hyr | hyr
          · exact (hvr hyr).elim
          · exact hyr
      have heven := hS v hv
      rw [hdeg] at heven
      norm_num at heven
    · apply even_subgraph_subtractive_coefficient_ge_one_edge_card_zero
      intro x y hxy
      change (SimpleGraph.induce (↑S : Set V) (SimpleGraph.starGraph r)).Adj x y at hxy
      rw [SimpleGraph.induce_adj, SimpleGraph.starGraph_adj] at hxy
      have hx : (x : V) = r := by
        by_contra hh
        exact hex ⟨x.1, x.2, hh⟩
      have hy : (y : V) = r := by
        by_contra hh
        exact hex ⟨y.1, y.2, hh⟩
      exact hxy.1 (by rw [hx, hy])
  · apply even_subgraph_subtractive_coefficient_ge_one_edge_card_zero
    intro x y hxy
    change (SimpleGraph.induce (↑S : Set V) (SimpleGraph.starGraph r)).Adj x y at hxy
    rw [SimpleGraph.induce_adj, SimpleGraph.starGraph_adj] at hxy
    rcases hxy.2 with hh | hh
    · exact hr (hh ▸ x.2)
    · exact hr (hh ▸ y.2)

private lemma even_subgraph_subtractive_coefficient_ge_one_star_card (N : ℕ) :
    (SimpleGraph.starGraph (0 : Fin (N + 1))).edgeFinset.card = N := by
  have h1 := SimpleGraph.IsTree.card_edgeFinset
    (SimpleGraph.isTree_starGraph (0 : Fin (N + 1)))
  simp only [Fintype.card_fin] at h1
  omega

/-- The order-subtractive term cannot be c * n with c < 1: for any c > 0 and k < 1, f_e^*(G) ≥ c * (m - k * n) fails on some graph. -/
theorem even_subgraph_subtractive_coefficient_ge_one : ∀ (c : ℝ) (hc : 0 < c) (k : ℝ) (hk : k < 1), ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (f_even_edges G : ℝ) ≥ c * ((G.edgeFinset.card : ℝ) - k * (Fintype.card V : ℝ)) := by
  intro c hc k hk h
  have hpos : 0 < 1 - k := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (k / (1 - k)))
  have hN2 : k / (1 - k) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hNk : k < (N : ℝ) * (1 - k) := by
    rw [div_lt_iff₀ hpos] at hN2
    linarith
  have hstar := h (Fin (N + 1)) (SimpleGraph.starGraph (0 : Fin (N + 1)))
  have hz : f_even_edges (SimpleGraph.starGraph (0 : Fin (N + 1))) = 0 :=
    even_subgraph_subtractive_coefficient_ge_one_star_zero 0
  have hc2 : (SimpleGraph.starGraph (0 : Fin (N + 1))).edgeFinset.card = N :=
    even_subgraph_subtractive_coefficient_ge_one_star_card N
  rw [hz, hc2] at hstar
  simp only [Fintype.card_fin] at hstar
  push_cast at hstar
  nlinarith
