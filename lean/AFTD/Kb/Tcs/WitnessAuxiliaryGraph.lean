import AFTD.Prelude

/-!
# witness_auxiliary_graph

Topic: graphs   Node: e181931e5455

Provenance: formalization of a published result. Source: arXiv:2612.46373, Definition 2.1

Given a simple graph G on vertex type V and a function W : V → Finset V assigning a finite subset of V to each vertex, witness_auxiliary_graph G W is the simple graph on vertex type V in which two vertices x and y are adjacent if and only if x ≠ y and either G.Adj x y holds or there exists some vertex v : V such that both x and y belong to the finite set W v.
-/

/-- The witness auxiliary graph Q_W has edge set E(G) ∪ ⋃_v binom(W_v, 2). -/
def witness_auxiliary_graph {V : Type*} (G : SimpleGraph V) (W : V → Finset V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (G.Adj x y ∨ ∃ v, x ∈ W v ∧ y ∈ W v)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.elim (fun hG => Or.inl hG.symm) (fun ⟨v, ha, hb⟩ => Or.inr ⟨v, hb, ha⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
