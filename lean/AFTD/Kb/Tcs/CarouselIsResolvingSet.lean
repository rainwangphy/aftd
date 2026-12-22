import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselDist

/-!
# carousel_is_resolving_set

Topic: graphs   Node: 8b030a67bdea

Provenance: formalization of a published result. Source: arXiv:2612.30319 Section 1

For a natural number k and a subset S of ZMod (2 * k + 1), S is a resolving set of the carousel tournament if for all vertices u and v in ZMod (2 * k + 1) with u ≠ v, there exists some w in S such that carousel_dist k w u ≠ carousel_dist k w v.
-/

/-- A set S resolves the carousel tournament on ZMod (2 * k + 1) if every pair of distinct vertices has different directed distances from some vertex in S. -/
def carousel_is_resolving_set (k : ℕ) (S : Set (ZMod (2 * k + 1))) : Prop := ∀ u v : ZMod (2 * k + 1), u ≠ v → ∃ w ∈ S, carousel_dist k w u ≠ carousel_dist k w v
