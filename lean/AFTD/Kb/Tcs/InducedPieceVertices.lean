import AFTD.Prelude
import AFTD.Kb.Tcs.ComponentRootNeighbors

/-!
# induced_piece_vertices

Topic: combinatorics   Node: 6f57b4aa458a

Provenance: formalization of a published result. Source: scout/2612-34985-a-leaf-condition-for-the-bukh-conlon-conjecture.md:1479

Given a finite type α, a simple graph T on α, and finite subsets R and I_C of α, induced_piece_vertices T R I_C is the set (Set α) of vertices belonging to the union of I_C and component_root_neighbors T R I_C.
-/

open Classical in
/-- The vertex set of an induced component piece as a Set α. -/
noncomputable def induced_piece_vertices {α : Type*} [Fintype α]
    (T : SimpleGraph α) (R : Finset α) (I_C : Finset α) : Set α := ↑(I_C ∪ component_root_neighbors T R I_C)
