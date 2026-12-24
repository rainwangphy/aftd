import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphIsOriented
import AFTD.Kb.Tcs.DigraphIsVertexTransitive
import AFTD.Kb.Tcs.DigraphHasInducedCopy
import AFTD.Kb.Tcs.DigraphIsSubgraphOf

/-!
# digraph_oriented_completion_of_distinct_differences

Topic: graphs   Node: ab63d2b1b773

Provenance: helper lemma. OP-297, Question 4.2 of arXiv:2610.18600, https://arxiv.org/html/2610.18600v1 . Directed variant for the cyclic completion bound. The undirected embedding argument appears in Sidon Sets in Groups and Induced Subgraphs of Cayley Graphs, Proposition 3.1, https://real.mtak.hu/110564/1/1-s2.0-S0195669885800019-main.pdf . Here ordered pairs must be distinguished even from their reversals.

Let G be an oriented digraph on V, A an additive abelian group and f an embedding of the vertex type V into A. Assume that for all a,b,c,d in V with a ≠ b, equality f(a) − f(b) = f(c) − f(d) implies a = c and b = d. Then there is an oriented vertex-transitive digraph H on A containing G both as an induced copy and as a subgraph, with H(x+t,y+t) equivalent to H(x,y) for all x,y,t in A.
-/

theorem digraph_oriented_completion_of_distinct_differences
    {V A : Type*} [AddCommGroup A] (G : Digraph V) (hG : digraph_is_oriented G)
    (f : V ↪ A) (sep : ∀ a b c d : V, a ≠ b → f a - f b = f c - f d → a = c ∧ b = d) :
    ∃ H : Digraph A, digraph_is_oriented H ∧ digraph_is_vertex_transitive H ∧
      digraph_has_induced_copy G H ∧ digraph_is_subgraph_of G H ∧
      ∀ x y t : A, H.Adj (x + t) (y + t) ↔ H.Adj x y := by
  let H : Digraph A := ⟨fun x y => ∃ a b, G.Adj a b ∧ f a - f b = x - y⟩
  have tr : ∀ x y t : A, H.Adj (x + t) (y + t) ↔ H.Adj x y := by
    intro x y t
    change (∃ a b, G.Adj a b ∧ f a - f b = x + t - (y + t)) ↔ _
    rw [add_sub_add_right_eq_sub]
  have edge_ne : ∀ a b, G.Adj a b → a ≠ b := by
    rintro a _ h rfl
    exact hG _ _ h h
  have ind : ∀ a b, H.Adj (f a) (f b) ↔ G.Adj a b := by
    intro a b
    constructor
    · rintro ⟨c,d,hcd,he⟩
      obtain ⟨rfl,rfl⟩ := sep c d a b (edge_ne _ _ hcd) he
      exact hcd
    · exact fun hab => ⟨a,b,hab,rfl⟩
  refine ⟨H, ?_, ?_, ⟨f, ind⟩, ⟨f, f.injective, fun a b => (ind a b).mpr⟩, tr⟩
  · rintro x y ⟨a,b,hab,he⟩ ⟨c,d,hcd,hd⟩
    have hrev : f a - f b = f d - f c := by
      rw [he, ← neg_sub (f c), hd, neg_sub]
    obtain ⟨rfl,rfl⟩ := sep a b d c (edge_ne _ _ hab) hrev
    exact hG _ _ hab hcd
  · intro x y
    refine ⟨{ toEquiv := Equiv.addRight (y - x)
              map_rel_iff' := fun {a b} => tr a b (y - x) }, ?_⟩
    change x + (y - x) = y
    abel
