import AFTD.Prelude

/-!
# one_vertex_gluing

Topic: graphs   Node: 7101a369f2a8

Provenance: formalization of a published result. Source: arXiv:2612.43846

Given a type V, a simple graph G on V, and a designated root vertex v_star : V, one_vertex_gluing G v_star is the simple graph on the sum type V ⊕ {v : V // v ≠ v_star} obtained by identifying two copies of G at v_star. Two vertices x and y are adjacent if and only if: (1) both are in the first copy (Sum.inl u, Sum.inl u') and adjacent in G; (2) both are in the second copy (Sum.inr w, Sum.inr w') and adjacent in G; or (3) one is Sum.inl v_star and the other is Sum.inr w with v_star adjacent to w.1 in G (or vice versa).
-/

/-- The one-vertex gluing of two copies of a graph at a designated root vertex. -/
def one_vertex_gluing {V : Type*} (G : SimpleGraph V) (v_star : V) :
    SimpleGraph (V ⊕ {v : V // v ≠ v_star}) := {
  Adj := fun x y => match x, y with
    | Sum.inl u, Sum.inl u' => G.Adj u u'
    | Sum.inr w, Sum.inr w' => G.Adj w.1 w'.1
    | Sum.inl u, Sum.inr w => u = v_star ∧ G.Adj v_star w.1
    | Sum.inr w, Sum.inl u => u = v_star ∧ G.Adj v_star w.1
  symm := ⟨by
    rintro (u | w) (u' | w') h
    · exact G.adj_symm h
    · exact h
    · exact h
    · exact G.adj_symm h⟩
  loopless := ⟨by
    rintro (u | w) h
    · exact G.loopless.irrefl u h
    · exact G.loopless.irrefl w.1 h⟩
}
