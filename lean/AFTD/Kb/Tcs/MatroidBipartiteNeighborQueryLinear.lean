import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIndepQueryTree
import AFTD.Kb.Tcs.MatroidIndepQueryTreeDepth
import AFTD.Kb.Tcs.MatroidIndepQueryTreeEval

/-!
# matroid_bipartite_neighbor_query_linear

Topic: algorithms   Node: 18c35c425dfd

Provenance: helper lemma. Exploratory single-vertex neighborhood group-query model related to arXiv:2611.23624 and OP-1998.

There is a constant C such that, on every finite labeled bipartite graph with r left and m right vertices, one fixed adaptive Boolean decision tree decides graph connectedness using at most C times r plus m queries; each valid query names one right vertex and a subset of left vertices and asks whether it has a neighbor in that subset, while all other encoded queries receive false.
-/

def matroid_bipartite_neighbor_query_linear : Prop :=
  ∃ C : ℕ, ∀ r m : ℕ,
    ∃ T : MatroidIndepQueryTree (Fin r ⊕ Fin m),
      T.depth ≤ C * (r + m) ∧
      ∀ (G : SimpleGraph (Fin r ⊕ Fin m)) (o : Finset (Fin r ⊕ Fin m) → Bool),
        (∀ a b : Fin r, ¬ G.Adj (Sum.inl a) (Sum.inl b)) →
        (∀ a b : Fin m, ¬ G.Adj (Sum.inr a) (Sum.inr b)) →
        (∀ Q, o Q = true ↔ ∃ e : Fin m,
          (∀ e' : Fin m, Sum.inr e' ∈ Q ↔ e' = e) ∧
          ∃ b : Fin r, Sum.inl b ∈ Q ∧ G.Adj (Sum.inl b) (Sum.inr e)) →
        (T.eval o = true ↔ G.Connected)
