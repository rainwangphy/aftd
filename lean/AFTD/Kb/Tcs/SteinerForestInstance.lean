import AFTD.Prelude

/-!
# SteinerForestInstance

Topic: approximation   Node: 0b5c495a41d4

Provenance: formalization of a published result. Source: Jain, Combinatorica 21(1):39-60 (2001)

A structure SteinerForestInstance (without type parameters) that bundles as internal fields: the vertex type V : Type, instances [fintypeV : Fintype V] and [decEqV : DecidableEq V], a simple graph G : SimpleGraph V, an edge cost function c : Sym2 V → ℝ, a nonnegativity hypothesis c_nonneg : ∀ e, 0 ≤ c e, a finite set of terminal pairs P : Finset (Sym2 V), a nonemptiness hypothesis P_nonempty : P.Nonempty, a distinctness hypothesis P_distinct : ∀ u v, s(u, v) ∈ P → u ≠ v, and a reachability hypothesis P_reachable : ∀ u v, s(u, v) ∈ P → G.Reachable u v.
-/

/-- A finite undirected instance of the uniform-demand Steiner forest problem. -/
structure SteinerForestInstance where
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  G : SimpleGraph V
  c : Sym2 V → ℝ
  c_nonneg : ∀ e, 0 ≤ c e
  P : Finset (Sym2 V)
  P_nonempty : P.Nonempty
  P_distinct : ∀ u v, s(u, v) ∈ P → u ≠ v
  P_reachable : ∀ u v, s(u, v) ∈ P → G.Reachable u v
