import AFTD.Prelude

/-!
# iterated_treewidth_le

Topic: graphs   Node: 2b6a0ba655ca

Provenance: formalization of a published result. Source: arXiv:2612.04784 (Iterated Treewidth), Sec. 1.1: itw(G) := 0 for complete G, otherwise 1 + min over tree-decompositions of max over bags of itw(G[B_x]); tree-decompositions as in Sec. 1 (bags ⊆ V(G), every edge in a bag, the nodes containing each vertex induce a non-empty connected subtree). Stated as the bound predicate itw(G[S]) ≤ k: by the definition, itw(G) ≤ k + 1 iff G is complete or some tree-decomposition has all bags of itw ≤ k, and itw(G) ≤ 0 iff G is complete. Recursion on k avoids well-founded recursion over induced subgraphs.

For a simple graph G on V, k : ℕ and a finite vertex set S : Finset V, iterated_treewidth_le G k S says itw(G[S]) ≤ k, by recursion on k: for k = 0, S is a clique of G ((S : Set V).Pairwise G.Adj); for k + 1, either S is a clique of G, or there are N : ℕ, a tree T : SimpleGraph (Fin N) (T.IsTree) and bags bag : Fin N → Finset V with every bag ⊆ S, both ends of every edge of G inside S in a common bag, every vertex of S in some bag, for every v ∈ S the induced subgraph T.induce {t | v ∈ bag t} connected (a tree decomposition of G[S]), and iterated_treewidth_le G k (bag t) for every node t.
-/

/-- iterated_treewidth_le G k S: the induced subgraph G[S] has iterated treewidth itw at most k. -/
def iterated_treewidth_le {V : Type*} (G : SimpleGraph V) : ℕ → Finset V → Prop
  | 0, S => (S : Set V).Pairwise G.Adj
  | k + 1, S => (S : Set V).Pairwise G.Adj ∨
      ∃ (N : ℕ) (T : SimpleGraph (Fin N)) (bag : Fin N → Finset V),
        T.IsTree ∧
        (∀ t, bag t ⊆ S) ∧
        (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t) ∧
        (∀ v ∈ S, ∃ t, v ∈ bag t) ∧
        (∀ v ∈ S, (T.induce {t | v ∈ bag t}).Connected) ∧
        ∀ t, iterated_treewidth_le G k (bag t)
