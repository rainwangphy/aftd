import AFTD.Prelude

/-!
# port_graph_same_circuit

Topic: graphs   Node: efbb5afc50bf

Provenance: formalization of a published result. Source: arXiv:2612.04090 Section 2

In an Eulerian port graph with port pairing π and edge involution τ, two ports p and q lie on the same circuit if they belong to the same connected component of the alternating matching graph, that is, if q is in the cycle of p or the cycle of τ p under π * τ.
-/

/-- Predicate indicating that two ports belong to the same circuit in the decomposition induced by port pairing π and edge matching τ. -/
def port_graph_same_circuit {P : Type*} [DecidableEq P] (π τ : Equiv.Perm P) (p q : P) : Prop := (π * τ).SameCycle p q ∨ (π * τ).SameCycle (τ p) q
