import AFTD.Prelude
import AFTD.Kb.Tcs.ComponentRootNeighbors
import AFTD.Kb.Tcs.InducedPieceVertices

/-!
# induced_piece_roots

Topic: combinatorics   Node: 9a7d7aabaa06

Provenance: formalization of a published result. Source: scout/2612-34985-a-leaf-condition-for-the-bukh-conlon-conjecture.md:1479

Given a finite type α, a simple graph T on α, and finite subsets R and I_C of α, induced_piece_roots T R I_C is the finite set of vertices in induced_piece_vertices T R I_C whose underlying value in α belongs to component_root_neighbors T R I_C.
-/

open Classical in
/-- The Finset of roots of the induced component piece. -/
noncomputable def induced_piece_roots {α : Type*} [Fintype α]
    (T : SimpleGraph α) (R : Finset α) (I_C : Finset α) :
    Finset (induced_piece_vertices T R I_C) := Finset.univ.filter (fun v => v.val ∈ component_root_neighbors T R I_C)
