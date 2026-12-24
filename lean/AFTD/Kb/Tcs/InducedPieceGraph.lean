import AFTD.Prelude
import AFTD.Kb.Tcs.ComponentRootNeighbors
import AFTD.Kb.Tcs.InducedPieceVertices

/-!
# induced_piece_graph

Topic: combinatorics   Node: fdaf2de6c82f

Provenance: formalization of a published result. Source: scout/2612-34985-a-leaf-condition-for-the-bukh-conlon-conjecture.md:1479

Given a finite type α, a simple graph T on α, and finite subsets R and I_C of α, induced_piece_graph T R I_C is the simple graph on induced_piece_vertices T R I_C induced from T.
-/

open Classical in
/-- The subgraph of T induced on induced_piece_vertices T R I_C. -/
noncomputable def induced_piece_graph {α : Type*} [Fintype α]
    (T : SimpleGraph α) (R : Finset α) (I_C : Finset α) :
    SimpleGraph (induced_piece_vertices T R I_C) := T.induce (induced_piece_vertices T R I_C)
