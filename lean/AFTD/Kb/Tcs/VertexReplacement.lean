import AFTD.Prelude

/-!
# vertexReplacement

Topic: graphs   Node: 8780e6d23af9

Provenance: formalization of a published result. Source: arXiv:2612.17153, Definition 3.2

Given a simple graph G on V, a simple graph H on W, a natural number d, a function p : Fin d → W mapping indices to port vertices of H, and for each vertex v of G a bijection ϕ v : G.incidenceSet v ≃ Fin d, vertexReplacement G H p ϕ is the simple graph on V × W formed via SimpleGraph.fromRel from the relation where (u, x) and (v, y) are related if either u = v and H.Adj x y, or G.Adj u v and x = p (ϕ u ⟨s(u, v), _⟩) and y = p (ϕ v ⟨s(u, v), _⟩).
-/

/-- The vertex replacement graph Γ_{G,H,ϕ} with vertex set V(G) × V(H). -/
noncomputable def vertexReplacement {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    {d : ℕ} (p : Fin d → W) (ϕ : ∀ v : V, G.incidenceSet v ≃ Fin d) : SimpleGraph (V × W) :=
  SimpleGraph.fromRel (fun a b =>
    (a.1 = b.1 ∧ H.Adj a.2 b.2) ∨
    (∃ (h : G.Adj a.1 b.1),
      a.2 = p (ϕ a.1 ⟨s(a.1, b.1), G.mk'_mem_incidenceSet_left_iff.2 h⟩) ∧
      b.2 = p (ϕ b.1 ⟨s(a.1, b.1), G.mk'_mem_incidenceSet_right_iff.2 h⟩)))
