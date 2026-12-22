import AFTD.Prelude

/-!
# carousel_tournament

Topic: graphs   Node: 6183add223a5

Provenance: formalization of a published result. Source: arXiv:2612.30319 Section 1

For a natural number k, the carousel tournament is the directed graph (Digraph) on vertex set ZMod (2 * k + 1) where there is an arc from i to j if and only if (j - i).val ∈ Finset.Icc 1 k.
-/

/-- The carousel tournament on ZMod (2 * k + 1) with an arc from i to j iff (j - i).val ∈ Finset.Icc 1 k. -/
def carousel_tournament (k : ℕ) : Digraph (ZMod (2 * k + 1)) where Adj i j := (j - i).val ∈ Finset.Icc 1 k
