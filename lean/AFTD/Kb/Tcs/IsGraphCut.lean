import AFTD.Prelude
import AFTD.Kb.Tcs.CutSubgraph

/-!
# is_graph_cut

Topic: combinatorics   Node: 5341801579b5

Provenance: formalization of a published result. Source: arXiv:2612.21463, Section 2

A set of edges C is a cut of a graph G if C = δ(A) for some vertex subset A.
-/

/-- A set of edges is a cut of G if it is the cut determined by some vertex subset A. -/
def is_graph_cut {V : Type*} (G : SimpleGraph V) (C : Set (Sym2 V)) : Prop :=
  ∃ A : Set V, C = (cut_subgraph G A).edgeSet
