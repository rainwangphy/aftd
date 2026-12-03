import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphDominationNumber
import AFTD.Kb.Tcs.SimpleGraphIsDominating

/-!
# simple_graph_domination_number_delete_edge_bounds

Topic: graphs   Node: 79db756c328e

Provenance: formalization of a published result. Source: arXiv:2611.41121, Lemma 4

For every finite simple graph G on a finite vertex type V and every edge e ∈ E(G), the domination number satisfies γ(G) ≤ γ(G - e) ≤ γ(G) + 1.
-/

/-- Bounds on the domination number under single-edge deletion: γ(G) ≤ γ(G - e) ≤ γ(G) + 1. -/
theorem simple_graph_domination_number_delete_edge_bounds {V : Type*} [Fintype V]
    (G : SimpleGraph V) (e : Sym2 V) (he : e ∈ G.edgeSet) :
    simple_graph_domination_number G ≤ simple_graph_domination_number (G.deleteEdges {e}) ∧
      simple_graph_domination_number (G.deleteEdges {e}) ≤ simple_graph_domination_number G + 1 := by
  classical
  constructor
  · -- Lower bound: γ(G) ≤ γ(G - e)
    unfold simple_graph_domination_number
    have hne : {k | ∃ S : Finset V, simple_graph_is_dominating (G.deleteEdges {e}) (S : Set V) ∧ S.card = k}.Nonempty := by
      use (Finset.univ : Finset V).card
      refine ⟨Finset.univ, ?_, rfl⟩
      intro v
      left
      exact Finset.mem_univ v
    obtain ⟨S, hdom, hScard⟩ := Nat.sInf_mem hne
    rw [← hScard]
    apply Nat.sInf_le
    refine ⟨S, ?_, rfl⟩
    intro v
    rcases hdom v with hv | ⟨u, hu, hadj⟩
    · left; exact hv
    · right; exact ⟨u, hu, G.deleteEdges_le {e} hadj⟩
  · -- Upper bound: γ(G - e) ≤ γ(G) + 1
    induction e using Sym2.ind with
    | _ x y =>
      unfold simple_graph_domination_number
      have hne : {k | ∃ S : Finset V, simple_graph_is_dominating G (S : Set V) ∧ S.card = k}.Nonempty := by
        use (Finset.univ : Finset V).card
        refine ⟨Finset.univ, ?_, rfl⟩
        intro v
        left
        exact Finset.mem_univ v
      obtain ⟨D, hD, hDcard⟩ := Nat.sInf_mem hne
      rw [← hDcard]
      let D' : Finset V := if x ∈ D then insert y D else insert x D
      have hdom : simple_graph_is_dominating (G.deleteEdges {s(x, y)}) (D' : Set V) := by
        intro v
        dsimp [D']
        split_ifs with hx
        · by_cases hvy : v = y
          · left; rw [hvy]; exact Finset.mem_insert_self y D
          · rcases hD v with hvD | ⟨u, hu, hadj⟩
            · left; exact Finset.mem_insert_of_mem hvD
            · by_cases hvx : v = x
              · left; rw [hvx]; exact Finset.mem_insert_of_mem hx
              · right
                refine ⟨u, Finset.mem_insert_of_mem hu, ?_⟩
                rw [SimpleGraph.deleteEdges_adj]
                refine ⟨hadj, ?_⟩
                intro heq
                rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hvy rfl
                · exact hvx rfl
        · by_cases hvx : v = x
          · left; rw [hvx]; exact Finset.mem_insert_self x D
          · rcases hD v with hvD | ⟨u, hu, hadj⟩
            · left; exact Finset.mem_insert_of_mem hvD
            · right
              refine ⟨u, Finset.mem_insert_of_mem hu, ?_⟩
              rw [SimpleGraph.deleteEdges_adj]
              refine ⟨hadj, ?_⟩
              intro heq
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
              rcases heq with ⟨hux, hvy⟩ | ⟨huy, hvx'⟩
              · subst hux; exact hx hu
              · exact hvx hvx'
      have hle : sInf {k | ∃ S : Finset V, simple_graph_is_dominating (G.deleteEdges {s(x, y)}) ↑S ∧ S.card = k} ≤ D'.card :=
        Nat.sInf_le ⟨D', hdom, rfl⟩
      have hcard : D'.card ≤ D.card + 1 := by
        dsimp [D']
        split_ifs
        · exact Finset.card_insert_le y D
        · exact Finset.card_insert_le x D
      exact le_trans hle hcard
