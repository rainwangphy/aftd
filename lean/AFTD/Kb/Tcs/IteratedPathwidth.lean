import AFTD.Prelude
import AFTD.Kb.Tcs.IteratedPathwidthLe

/-!
# iterated_pathwidth

Topic: graphs   Node: ae3eba5edd7a

Provenance: formalization of a published result. Source: arXiv:2612.04784 Section 1.1

The iterated pathwidth of a finite simple graph G is the minimum (infimum in ℕ∞) natural number k such that iterated_pathwidth_le G k Finset.univ holds.
-/

/-- The iterated pathwidth IPW(G) of a finite graph G, taking values in ℕ∞. -/
noncomputable def iterated_pathwidth {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ∞ := ⨅ k ∈ {k | iterated_pathwidth_le G k Finset.univ}, (k : ℕ∞)
