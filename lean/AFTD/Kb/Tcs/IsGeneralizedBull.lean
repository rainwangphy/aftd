import AFTD.Prelude

/-!
# is_generalized_bull

Topic: graphs   Node: 22502dc1783f

Provenance: formalization of a published result. Source: arXiv:2612.17055 Section 1 and Section 4

A simple graph G on vertex type V is a generalized bull if there exist four pairwise distinct vertices u, a, b, v such that u-a-b-v forms an induced path in G, and every other vertex w is adjacent to both a and b and to neither u nor v.
-/

/-- A graph is a generalized bull if it has an induced path u-a-b-v and all other vertices are adjacent to both a and b and neither u nor v. -/
def is_generalized_bull {V : Type*} (G : SimpleGraph V) : Prop := ∃ (u a b v : V),
    u ≠ a ∧ u ≠ b ∧ u ≠ v ∧ a ≠ b ∧ a ≠ v ∧ b ≠ v ∧
    G.Adj u a ∧ G.Adj a b ∧ G.Adj b v ∧
    ¬ G.Adj u v ∧ ¬ G.Adj u b ∧ ¬ G.Adj v a ∧
    ∀ w : V, w ≠ u ∧ w ≠ a ∧ w ≠ b ∧ w ≠ v →
      G.Adj w a ∧ G.Adj w b ∧ ¬ G.Adj w u ∧ ¬ G.Adj w v
