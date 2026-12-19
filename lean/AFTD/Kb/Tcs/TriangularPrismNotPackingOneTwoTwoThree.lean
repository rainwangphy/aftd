import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsPackingColorable
import AFTD.Kb.Tcs.TriangularPrism
import AFTD.Kb.Tcs.SimpleGraphIsPackingColoring

/-!
# triangular_prism_not_packing_one_two_two_three

Topic: graphs   Node: a7910fba853f

Provenance: helper lemma. arXiv:2612.28970 Proposition 5.2(iii)

The triangular prism K₃ □ K₂ has no packing (1,2,2,3)-coloring.
-/

def triangular_prism_not_packing_one_two_two_three_embed (c : Fin 3 × Fin 2 → Fin 4) (u : Fin 3 × Fin 2) : Fin 2 ⊕ Fin 3 :=
  match c u with
  | 0 => Sum.inl u.2
  | 1 => Sum.inr 0
  | 2 => Sum.inr 1
  | 3 => Sum.inr 2

lemma triangular_prism_not_packing_one_two_two_three_edist_completeGraph_le_one {α : Type*} (x y : α) :
    (SimpleGraph.completeGraph α).edist x y ≤ 1 := by
  by_cases h : x = y
  · subst h
    rw [SimpleGraph.edist_self]
    exact bot_le
  · rw [SimpleGraph.edist_top_of_ne h]

lemma triangular_prism_not_packing_one_two_two_three_edist_le_two (u v : Fin 3 × Fin 2) :
    triangular_prism.edist u v ≤ 2 := by
  change (SimpleGraph.completeGraph (Fin 3) □ SimpleGraph.completeGraph (Fin 2)).edist u v ≤ 2
  rw [SimpleGraph.edist_boxProd]
  have h1 := triangular_prism_not_packing_one_two_two_three_edist_completeGraph_le_one u.1 v.1
  have h2 := triangular_prism_not_packing_one_two_two_three_edist_completeGraph_le_one u.2 v.2
  have hsum : (SimpleGraph.completeGraph (Fin 3)).edist u.1 v.1 + (SimpleGraph.completeGraph (Fin 2)).edist u.2 v.2 ≤ 1 + 1 :=
    add_le_add h1 h2
  exact hsum

lemma triangular_prism_not_packing_one_two_two_three_edist_le_one_of_snd_eq {u v : Fin 3 × Fin 2} (h : u.2 = v.2) :
    triangular_prism.edist u v ≤ 1 := by
  change (SimpleGraph.completeGraph (Fin 3) □ SimpleGraph.completeGraph (Fin 2)).edist u v ≤ 1
  rw [SimpleGraph.edist_boxProd]
  have h1 := triangular_prism_not_packing_one_two_two_three_edist_completeGraph_le_one u.1 v.1
  rw [h, SimpleGraph.edist_self, add_zero]
  exact h1

lemma triangular_prism_not_packing_one_two_two_three_color_ne_zero_injective (c : Fin 3 × Fin 2 → Fin 4)
    (hc : simple_graph_is_packing_coloring triangular_prism ![1, 2, 2, 3] c)
    {u v : Fin 3 × Fin 2} (heq : c u = c v) (hne : c u ≠ 0) : u = v := by
  by_contra h_diff
  have h_lt := hc heq h_diff
  have h_le := triangular_prism_not_packing_one_two_two_three_edist_le_two u v
  have h_ge : 2 ≤ (![1, 2, 2, 3] : Fin 4 → ℕ) (c u) := by
    generalize hc_u : c u = cu
    rw [hc_u] at hne
    revert hne
    fin_cases cu <;> decide
  have h_ge_cast : (2 : ℕ∞) ≤ ↑((![1, 2, 2, 3] : Fin 4 → ℕ) (c u)) := by
    exact_mod_cast h_ge
  have : (2 : ℕ∞) < triangular_prism.edist u v := lt_of_le_of_lt h_ge_cast h_lt
  exact lt_irrefl _ (this.trans_le h_le)

lemma triangular_prism_not_packing_one_two_two_three_color_zero_snd_ne (c : Fin 3 × Fin 2 → Fin 4)
    (hc : simple_graph_is_packing_coloring triangular_prism ![1, 2, 2, 3] c)
    {u v : Fin 3 × Fin 2} (heq_u : c u = 0) (heq_v : c v = 0) (h_diff : u ≠ v) :
    u.2 ≠ v.2 := by
  intro h_snd
  have heq : c u = c v := by rw [heq_u, heq_v]
  have h_lt := hc heq h_diff
  have hs0 : (![1, 2, 2, 3] : Fin 4 → ℕ) (c u) = 1 := by rw [heq_u]; rfl
  have h_le := triangular_prism_not_packing_one_two_two_three_edist_le_one_of_snd_eq h_snd
  rw [hs0] at h_lt
  exact lt_irrefl _ (h_lt.trans_le h_le)

lemma triangular_prism_not_packing_one_two_two_three_embed_injective (c : Fin 3 × Fin 2 → Fin 4)
    (hc : simple_graph_is_packing_coloring triangular_prism ![1, 2, 2, 3] c) :
    Function.Injective (triangular_prism_not_packing_one_two_two_three_embed c) := by
  intro u v huv
  generalize hcu : c u = cu
  generalize hcv : c v = cv
  unfold triangular_prism_not_packing_one_two_two_three_embed at huv
  rw [hcu, hcv] at huv
  fin_cases cu <;> fin_cases cv
  · injection huv with hsnd
    by_contra h_diff
    exact triangular_prism_not_packing_one_two_two_three_color_zero_snd_ne c hc hcu hcv h_diff hsnd
  · injection huv
  · injection huv
  · injection huv
  · injection huv
  · have heq : c u = c v := by rw [hcu, hcv]
    have hne : c u ≠ 0 := by rw [hcu]; decide
    exact triangular_prism_not_packing_one_two_two_three_color_ne_zero_injective c hc heq hne
  · injection huv with h'; cases h'
  · injection huv with h'; cases h'
  · injection huv
  · injection huv with h'; cases h'
  · have heq : c u = c v := by rw [hcu, hcv]
    have hne : c u ≠ 0 := by rw [hcu]; decide
    exact triangular_prism_not_packing_one_two_two_three_color_ne_zero_injective c hc heq hne
  · injection huv with h'; cases h'
  · injection huv
  · injection huv with h'; cases h'
  · injection huv with h'; cases h'
  · have heq : c u = c v := by rw [hcu, hcv]
    have hne : c u ≠ 0 := by rw [hcu]; decide
    exact triangular_prism_not_packing_one_two_two_three_color_ne_zero_injective c hc heq hne

/-- The triangular prism K₃ □ K₂ has no packing (1,2,2,3)-coloring. -/
theorem triangular_prism_not_packing_one_two_two_three :
    ¬ simple_graph_is_packing_colorable triangular_prism ![1, 2, 2, 3] := by
  rintro ⟨c, hc⟩
  have hinj := triangular_prism_not_packing_one_two_two_three_embed_injective c hc
  have hle := Fintype.card_le_of_injective (triangular_prism_not_packing_one_two_two_three_embed c) hinj
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hle
  revert hle
  decide
