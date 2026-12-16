import AFTD.Prelude

/-!
# cut_subgraph

Topic: combinatorics   Node: 3cd3028c752f

Provenance: formalization of a published result. Source: arXiv:2612.21463, Section 2

For a graph G and vertex subset A, the cut subgraph is the spanning subgraph of G whose edges have one endpoint in A and one endpoint outside A.
-/

/-- The cut subgraph (V(G), δ(A)) consisting of edges of G with exactly one endpoint in A. -/
def cut_subgraph {V : Type*} (G : SimpleGraph V) (A : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; exact ⟨h2, h1⟩
    · left; exact ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun u h => by
    rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 h1
    · exact h1 h2⟩
