import AFTD.Prelude
import AFTD.Kb.Tcs.IteratedTreewidthLe

/-!
# iterated_treewidth

Topic: graphs   Node: 32a548e06ce1

Provenance: formalization of a published result. Source: arXiv:2612.04784 Section 1.1 -- Iterated Treewidth

The iterated treewidth of a finite simple graph G is the minimum (infimum in ℕ∞) natural number k such that iterated_treewidth_le G k Finset.univ holds.
-/

/-- The iterated treewidth itw(G) of a finite simple graph G, defined as the infimum of all k such that G has iterated treewidth at most k. -/
noncomputable def iterated_treewidth {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ∞ := ⨅ k ∈ {k | iterated_treewidth_le G k Finset.univ}, (k : ℕ∞)
