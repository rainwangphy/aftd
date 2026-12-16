import AFTD.Prelude

/-!
# is_generalized_rake

Topic: graphs   Node: 9e33443dcafe

Provenance: original. Related work: arXiv:2612.17645 after Thm 2.2; Open Problem OP-3567

A simple graph T on vertex type V is a generalized rake if T is a tree and there exists a subset P of V and a natural number n such that the induced subgraph on P is isomorphic to SimpleGraph.pathGraph n, and for every connected component C of the induced subgraph on the complement of P, there exists a natural number m such that the induced subgraph on C.supp is isomorphic to SimpleGraph.pathGraph m.
-/

/-- A generalized rake is a tree with a spine path P such that every component of T \ P is a path graph. -/
def is_generalized_rake {V : Type*} (T : SimpleGraph V) : Prop := T.IsTree ∧ ∃ (P : Set V) (n : ℕ), Nonempty ((T.induce P) ≃g SimpleGraph.pathGraph n) ∧
    ∀ C : (T.induce (Pᶜ : Set V)).ConnectedComponent,
      ∃ m : ℕ, Nonempty (((T.induce (Pᶜ : Set V)).induce C.supp) ≃g SimpleGraph.pathGraph m)
