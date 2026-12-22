import AFTD.Prelude

/-!
# chromaticSum

Topic: combinatorial_games   Node: 87da471552a3

Provenance: formalization of a published result. Source: arXiv:2612.32287 Section 1

The chromatic sum of a finite simple graph G is the infimum over all proper colorings c : V(G) → ℤ⁺ of the sum of colors ∑_{v ∈ V(G)} c(v).
-/

/-- The chromatic sum of a finite simple graph is the minimum sum of vertex colors over all proper colorings with positive integer colors. -/
noncomputable def chromaticSum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := sInf (Set.range fun c : G.Coloring ℕ+ ↦ ∑ v, (c v : ℕ))
