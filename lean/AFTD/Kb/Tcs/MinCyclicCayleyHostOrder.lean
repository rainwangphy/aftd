import AFTD.Prelude
import AFTD.Kb.Tcs.IsAbelianCayleyHost

/-!
# min_cyclic_cayley_host_order

Topic: graphs   Node: 1c2c3b74262a

Provenance: formalization of a published result. Source: arXiv:2611.38607 Definition 1.1

The minimum order eta_cyc(G) of a cyclic Cayley host for a simple graph G is the infimum of all positive integers N such that the cyclic group ZMod N is an abelian Cayley host for G.
-/

/-- The minimum order of a cyclic Cayley host for a simple graph G. -/
noncomputable def min_cyclic_cayley_host_order {V : Type*} (G : SimpleGraph V) : ℕ := sInf { N : ℕ | 0 < N ∧ is_abelian_cayley_host G (ZMod N) }
