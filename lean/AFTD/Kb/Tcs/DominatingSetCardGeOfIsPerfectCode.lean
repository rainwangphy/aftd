import AFTD.Prelude
import AFTD.Kb.Tcs.IsPerfectCode
import AFTD.Kb.Tcs.SimpleGraphIsDominating

/-!
# dominating_set_card_ge_of_is_perfect_code

Topic: graphs   Node: b1fcfaa8e240

Provenance: helper lemma. arXiv:2611.41121 Proposition 2 (Maximum Edge Repair Costs of Perfect Codes in Graphs)

Let G be a finite simple graph on vertex type V. If C is a perfect code of G and S is a dominating set of G, then the cardinality of C is at most the cardinality of S.
-/

/-- The cardinality of any perfect code is at most the cardinality of any dominating set. -/
theorem dominating_set_card_ge_of_is_perfect_code {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C S : Finset V)
    (hC : is_perfect_code G (C : Set V)) (hS : simple_graph_is_dominating G (S : Set V)) :
    C.card ≤ S.card := by
  have h_dom : ∀ v : V, ∃ u ∈ (S : Set V), u = v ∨ G.Adj u v := by
    intro v
    rcases hS v with hv | ⟨u, hu, hadj⟩
    · exact ⟨v, hv, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr hadj⟩
  choose f hfS hfadj using h_dom
  have h_maps : Set.MapsTo f (C : Set V) (S : Set V) := fun c _ => hfS c
  have h_inj : (C : Set V).InjOn f := by
    intro c1 hc1 c2 hc2 hfc
    have h1 : c1 = f c1 ∨ G.Adj c1 (f c1) := by
      rcases hfadj c1 with h | h
      · exact Or.inl h.symm
      · exact Or.inr (G.adj_symm h)
    have h2 : c2 = f c1 ∨ G.Adj c2 (f c1) := by
      rw [hfc]
      rcases hfadj c2 with h | h
      · exact Or.inl h.symm
      · exact Or.inr (G.adj_symm h)
    have hu := hC (f c1)
    exact hu.unique ⟨hc1, h1⟩ ⟨hc2, h2⟩
  exact Finset.card_le_card_of_injOn f h_maps h_inj
