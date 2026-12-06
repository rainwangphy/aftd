import AFTD.Prelude
import AFTD.Kb.Tcs.IsChemicalGraph
import AFTD.Kb.Tcs.WienerIndex

/-!
# wiener_minimal_chemical_is_four_regular_five

Topic: graphs   Node: 3374b36c92b3

Provenance: formalization of a published result. Source: arXiv:2612.04745 Cor. 6.2

Every chemical graph on 5 vertices with minimum Wiener index among all chemical graphs on 5 vertices is 4-regular.
-/

open scoped Classical in
private theorem wiener_minimal_chemical_is_four_regular_five_top_chemical :
    is_chemical_graph (⊤ : SimpleGraph (Fin 5)) := by
  constructor
  · exact SimpleGraph.connected_top
  · intro v
    rw [← SimpleGraph.card_neighborSet_eq_degree]
    simp only [SimpleGraph.neighborSet_top]
    have : Fintype.card {x : Fin 5 // ¬x = v} = 4 := by
      rw [Fintype.card_subtype_compl]
      simp
    exact le_of_eq this

open scoped Classical in
private theorem wiener_minimal_chemical_is_four_regular_five_top_lt
    (G : SimpleGraph (Fin 5)) (hGconn : G.Connected) (hne : G ≠ ⊤) :
    wiener_index (⊤ : SimpleGraph (Fin 5)) < wiener_index G := by
  have hex : ∃ u v : Fin 5, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra hc
    apply hne
    ext u v
    simp only [SimpleGraph.top_adj]
    refine ⟨fun h_adj => h_adj.ne, fun h_ne => ?_⟩
    by_contra h_not
    exact hc ⟨u, v, h_ne, h_not⟩
  obtain ⟨u, v, hne_uv, h_not_adj⟩ := hex
  unfold wiener_index
  apply Finset.sum_lt_sum
  · intro e _
    rcases e with ⟨x, y⟩
    simp only [Sym2.lift_mk]
    by_cases hxy : x = y
    · subst hxy
      simp
    · rw [SimpleGraph.dist_top_of_ne hxy]
      exact hGconn.pos_dist_of_ne hxy
  · refine ⟨s(u, v), Finset.mem_univ _, ?_⟩
    simp only [Sym2.lift_mk]
    rw [SimpleGraph.dist_top_of_ne hne_uv]
    exact hGconn.one_lt_dist_of_ne_of_not_adj hne_uv h_not_adj

open scoped Classical in
/-- The Wiener-minimal chemical graph conjecture holds for the base case n = 5. -/
theorem wiener_minimal_chemical_is_four_regular_five
    (G : SimpleGraph (Fin 5)) (hG : is_chemical_graph G)
    (hmin : ∀ H : SimpleGraph (Fin 5), is_chemical_graph H → wiener_index G ≤ wiener_index H) :
    G.IsRegularOfDegree 4 := by
  have htop_chem := wiener_minimal_chemical_is_four_regular_five_top_chemical
  have hle := hmin ⊤ htop_chem
  by_cases hne : G = ⊤
  · subst hne
    intro v
    rw [← SimpleGraph.card_neighborSet_eq_degree]
    simp only [SimpleGraph.neighborSet_top]
    change Fintype.card {x : Fin 5 // ¬x = v} = 4
    rw [Fintype.card_subtype_compl]
    simp
  · have hlt := wiener_minimal_chemical_is_four_regular_five_top_lt G hG.1 hne
    exact False.elim (lt_irrefl _ (hlt.trans_le hle))
