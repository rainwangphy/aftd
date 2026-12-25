import AFTD.Prelude

/-!
# is_hypercube_resolving_set

Topic: combinatorics   Node: e5acc78291e3

Provenance: formalization of a published result. Source: arXiv:2612.39091, Sec. 1

A finite set S : Finset (Fin n → Bool) of vertices in the binary hypercube of dimension n is a resolving set if for all x y : Fin n → Bool, if hammingDist x s = hammingDist y s for every s ∈ S, then x = y.
-/

/-- A finite set S of vertices in the binary hypercube {0, 1}^n is a resolving set if Hamming distances to S distinguish all vertices. -/
def is_hypercube_resolving_set (n : ℕ) (S : Finset (Fin n → Bool)) : Prop := ∀ x y : Fin n → Bool, (∀ s ∈ S, hammingDist x s = hammingDist y s) → x = y
