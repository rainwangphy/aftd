import AFTD.Prelude
import AFTD.Kb.Tcs.IsZeroForcingSet

/-!
# simple_graph_zero_forcing_number

Topic: graphs   Node: 05943577236d

Provenance: formalization of a published result. Source: arXiv:2612.08785 Section 1

The zero forcing number Z(G) of a simple graph G is the minimum cardinality of a zero forcing set of G.
-/

/-- The zero forcing number of a simple graph is the minimum cardinality of a zero forcing set. -/
noncomputable def simple_graph_zero_forcing_number {V : Type*} (G : SimpleGraph V) : ℕ := sInf { n : ℕ | ∃ S : Finset V, is_zero_forcing_set G (S : Set V) ∧ S.card = n }
