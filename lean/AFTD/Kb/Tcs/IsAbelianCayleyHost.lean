import AFTD.Prelude

/-!
# is_abelian_cayley_host

Topic: graphs   Node: c269ebfd8d88

Provenance: formalization of a published result. Source: arXiv:2611.38607 Definition 1.1

An additive abelian group A is an abelian Cayley host for a simple graph G if there exists a connection set S in A such that G is isomorphic to an induced subgraph of the Cayley graph of A with respect to S.
-/

/-- An additive abelian group A is an abelian Cayley host for G if G embeds as an induced subgraph into some Cayley graph over A. -/
def is_abelian_cayley_host {V : Type*} (G : SimpleGraph V) (A : Type*) [AddCommGroup A] : Prop := ∃ S : Set A, Nonempty (G ↪g SimpleGraph.addCayley S)
