import AFTD.Prelude

/-!
# TimeExpandedArc

Topic: distributed   Node: 794d9bde1a0e

Provenance: formalization of a published result. Source: arXiv:2611.37489 Section 5

For a vertex type V, a simple graph G on V, and a time bound T : ℕ, TimeExpandedArc V G T is the inductive type of directed arcs in the time-expanded network with two constructors: storage u t for u : V and t : Fin T (representing a storage arc from (u, t) to (u, t+1)), and comm u w h t for u, w : V, h : G.Adj u w, and t : Fin T (representing a communication arc from (u, t) to (w, t+1)), without specifying arc capacities.
-/

/-- The time-expanded network G^[T] has storage arcs and communication arcs between space-time nodes. -/
inductive TimeExpandedArc (V : Type*) (G : SimpleGraph V) (T : ℕ) | storage (u : V) (t : Fin T) : TimeExpandedArc V G T
  | comm (u w : V) (h : G.Adj u w) (t : Fin T) : TimeExpandedArc V G T
