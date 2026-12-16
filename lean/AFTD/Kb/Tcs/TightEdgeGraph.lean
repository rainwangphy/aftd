import AFTD.Prelude

/-!
# tight_edge_graph

Topic: combinatorics   Node: e0c1378b14b7

Provenance: formalization of a published result. Source: arXiv:2612.21463, Section 2

For a graph G and an integer labeling f, the tight-edge graph is the spanning subgraph of G whose edges are the pairs uv adjacent in G with |f(u) - f(v)| = 1.
-/

/-- The spanning subgraph of tight edges where adjacent vertices have label difference exactly 1. -/
def tight_edge_graph {V : Type*} (G : SimpleGraph V) (f : V → ℤ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ |f u - f v| = 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2⟩⟩
  loopless := ⟨fun u h => by
    have h1 : |f u - f u| = 0 := by simp
    have h2 := h.2
    omega⟩
