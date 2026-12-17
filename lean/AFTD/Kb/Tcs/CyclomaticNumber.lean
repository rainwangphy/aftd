import AFTD.Prelude

/-!
# cyclomatic_number

Topic: graphs   Node: 11272a7b66bf

Provenance: formalization of a published result. Source: arXiv:2612.25511, Section 1

The cyclomatic number of a finite simple graph G is |E(G)| - |V(G)| + 1.
-/

/-- The cyclomatic number |E| - |V| + 1 of a finite simple graph. -/
def cyclomatic_number {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℤ := (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) + 1
