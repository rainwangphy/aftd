import AFTD.Prelude

/-!
# graph_has_coherent_2_coloring

Topic: combinatorics   Node: 88e0ac662ccf

Provenance: formalization of a published result. Source: scout/2612-26857-coherent-colorings-of-matroids.md:329

A graph G admits a coherent 2-coloring with respect to edge sets X and Y if its edge set can be partitioned into two sets E_1 and E_2 such that each of E_1 \ X, E_1 \ Y, E_2 \ X, and E_2 \ Y is acyclic in G.
-/

/-- A graph admits a coherent 2-coloring with respect to edge sets X and Y if its edges partition into two sets that are acyclic when removing X or Y. -/
def graph_has_coherent_2_coloring {V : Type*} (G : SimpleGraph V) (X Y : Set (Sym2 V)) : Prop := ∃ E₁ E₂ : Set (Sym2 V),
    E₁ ∪ E₂ = G.edgeSet ∧ Disjoint E₁ E₂ ∧
    (SimpleGraph.fromEdgeSet (E₁ \ X)).IsAcyclic ∧
    (SimpleGraph.fromEdgeSet (E₁ \ Y)).IsAcyclic ∧
    (SimpleGraph.fromEdgeSet (E₂ \ X)).IsAcyclic ∧
    (SimpleGraph.fromEdgeSet (E₂ \ Y)).IsAcyclic
