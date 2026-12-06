import AFTD.Prelude
import AFTD.Kb.Tcs.IsAbelianCayleyHost

/-!
# min_abelian_cayley_host_order

Topic: graphs   Node: a986172d0d25

Provenance: formalization of a published result. Source: arXiv:2611.38607 Definition 1.1

The minimum order eta(G) of an abelian Cayley host for a simple graph G is the infimum of the cardinalities of all finite abelian groups that are Cayley hosts for G.
-/

/-- The minimum order of an abelian Cayley host for a simple graph G. -/
noncomputable def min_abelian_cayley_host_order {V : Type*} (G : SimpleGraph V) : ℕ := sInf { n : ℕ | ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A), Fintype.card A = n ∧ is_abelian_cayley_host G A }
