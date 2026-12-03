import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsDominating

/-!
# simple_graph_exists_dominating_insert_of_delete_edge

Topic: graphs   Node: 760995f00e68

Provenance: helper lemma. arXiv:2611.41121

Let G be a simple graph on vertex type V and e an edge of G. If S is a dominating set of G, then there exists a vertex v in V such that the set insert v S (obtained by adding v to S) is a dominating set of G - e.
-/

private lemma simple_graph_exists_dominating_insert_of_delete_edge_aux {V : Type*}
    (G : SimpleGraph V) (x y : V) (S : Set V)
    (hS : simple_graph_is_dominating G S) :
    ∃ v : V, simple_graph_is_dominating (G.deleteEdges {s(x, y)}) (insert v S) := by
  have hD : ∀ {a b : V}, G.Adj a b → s(a, b) ≠ s(x, y) →
      (G.deleteEdges {s(x, y)}).Adj a b := by
    intro a b hab hne
    rw [SimpleGraph.deleteEdges, SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj]
    exact ⟨hab, fun h => hne (by simpa using h.1)⟩
  by_cases hx : x ∈ S
  · refine ⟨y, ?_⟩
    intro w
    by_cases hw : w ∈ S
    · exact Or.inl (by simp [hw])
    · by_cases hwy : w = y
      · exact Or.inl (by simp [hwy])
      · right
        obtain ⟨u, huS, huw⟩ := (hS w).resolve_left hw
        refine ⟨u, by simp [huS], ?_⟩
        have hne : s(u, w) ≠ s(x, y) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨hu, hw'⟩ | ⟨hu, hw'⟩
          · exact hwy hw'
          · exact hw (hw' ▸ hx)
        exact hD huw hne
  · refine ⟨x, ?_⟩
    intro w
    by_cases hw : w ∈ S
    · exact Or.inl (by simp [hw])
    · by_cases hwx : w = x
      · exact Or.inl (by simp [hwx])
      · right
        obtain ⟨u, huS, huw⟩ := (hS w).resolve_left hw
        refine ⟨u, by simp [huS], ?_⟩
        have hne : s(u, w) ≠ s(x, y) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨hu, hw'⟩ | ⟨hu, hw'⟩
          · exact hx (hu ▸ huS)
          · exact hwx hw'
        exact hD huw hne

/-- Adding at most one vertex to a dominating set of G yields a dominating set after single-edge deletion. -/
theorem simple_graph_exists_dominating_insert_of_delete_edge {V : Type*}
    (G : SimpleGraph V) (e : Sym2 V) (he : e ∈ G.edgeSet) (S : Set V)
    (hS : simple_graph_is_dominating G S) :
    ∃ v : V, simple_graph_is_dominating (G.deleteEdges {e}) (insert v S) := by
  have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet he
  exact Sym2.ind (fun x y =>
    simple_graph_exists_dominating_insert_of_delete_edge_aux G x y S hS) e
