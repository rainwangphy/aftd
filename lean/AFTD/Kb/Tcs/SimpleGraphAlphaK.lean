import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsKBoundedIndep

/-!
# simple_graph_alpha_k

Topic: graphs   Node: efc740bb19df

Provenance: formalization of a published result. Source: arXiv:2612.41282, Section 1

The k-independence number of a finite simple graph G is the maximum cardinality of a vertex subset S of G inducing a subgraph with maximum degree at most k.
-/

/-- The k-independence number: maximum cardinality of a vertex set inducing a subgraph with maximum degree at most k. -/
noncomputable def simple_graph_alpha_k {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ := sSup { n | ∃ S : Finset V, simple_graph_is_k_bounded_indep G k S ∧ S.card = n }
