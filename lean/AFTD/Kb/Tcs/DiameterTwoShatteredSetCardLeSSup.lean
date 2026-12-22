import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphShatteredByThreeColorings

/-!
# diameter_two_shattered_set_card_le_sSup

Topic: combinatorics   Node: 8942e26f4785

Provenance: helper lemma. arXiv:2612.30951 "3-Colorability of Graphs of Diameter 2 in Quasi-Polynomial Time via PAC List Learning", Sec. 5, para. 4

For any n-vertex simple graph G of extended diameter at most 2 and any subset X shattered by proper 3-colorings of G, the cardinality of X is at most the supremum of cardinalities of proper 3-coloring shattered sets in n-vertex simple graphs of extended diameter at most 2.
-/

/-- For any n-vertex simple graph of extended diameter at most 2, every proper 3-coloring shattered set has cardinality at most the supremum over all such graphs. -/
theorem diameter_two_shattered_set_card_le_sSup (n : ℕ)
    (G : SimpleGraph (Fin n)) (hG : G.ediam ≤ 2)
    (X : Finset (Fin n)) (hX : simple_graph_shattered_by_three_colorings G (↑X)) :
    X.card ≤ sSup { k : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : G.ediam ≤ 2) (X : Finset (Fin n)),
      simple_graph_shattered_by_three_colorings G (↑X) ∧ X.card = k } := by
  let S : Set ℕ := { k : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : G.ediam ≤ 2) (X : Finset (Fin n)),
      simple_graph_shattered_by_three_colorings G (↑X) ∧ X.card = k }
  have hmem : X.card ∈ S := ⟨G, hG, X, hX, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨n, ?_⟩
    rintro k ⟨G', hG', X', hX', rfl⟩
    simpa using Finset.card_le_univ X'
  exact le_csSup hbdd hmem
