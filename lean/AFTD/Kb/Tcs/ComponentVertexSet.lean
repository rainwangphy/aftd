import AFTD.Prelude

/-!
# component_vertex_set

Topic: combinatorics   Node: 15dd6c8a1106

Provenance: formalization of a published result. Source: scout/2612-34985-a-leaf-condition-for-the-bukh-conlon-conjecture.md:1479

Given a finite type α, a simple graph T on α, a finite subset R of α, and a connected component C of the subgraph of T induced on the complement Finset.univ \ R of R in α, component_vertex_set T R C is the finite set (Finset α) of vertices of α that belong to the connected component C (obtained by taking the support of C in the subtype, mapping it back to α via Subtype.val, and converting to a Finset).
-/

open Classical in
/-- The Finset of vertices in α corresponding to a connected component C of T[univ \ R]. -/
noncomputable def component_vertex_set {α : Type*} [Fintype α]
    (T : SimpleGraph α) (R : Finset α)
    (C : (T.induce (↑(Finset.univ \ R) : Set α)).ConnectedComponent) : Finset α := (C.supp.image Subtype.val).toFinset
