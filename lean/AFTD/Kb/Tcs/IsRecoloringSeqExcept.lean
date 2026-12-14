import AFTD.Prelude

/-!
# is_recoloring_seq_except

Topic: graphs   Node: 992ebd07cf92

Provenance: formalization of a published result. Source: arXiv:2612.08268, Section 2

A recoloring sequence on G - v from α to β for list assignment L : V → Finset C is a non-empty list of colorings σ' : List (V → C) starting at α, ending at a coloring agreeing with β on all vertices other than v, such that every coloring c in σ' satisfies c v = α v and c u ∈ L u for all u ≠ v, every c in σ' is proper on G outside v (c u ≠ c w for all adjacent u, w distinct from v), and each transition between consecutive colorings in σ' changes the color of exactly one vertex in V \ {v} while preserving the color of v.
-/

/-- A recoloring sequence on G - v from α to β keeps v fixed at α(v) and recolors only vertices in V \ {v} using proper list-coloring steps of G - v. -/
def is_recoloring_seq_except {V C : Type*} [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) (L : V → Finset C) (v : V) (α β : V → C) (σ' : List (V → C)) : Prop := σ' ≠ [] ∧
  σ'.head? = some α ∧
  (∃ β', σ'.getLast? = some β' ∧ ∀ u ≠ v, β' u = β u) ∧
  (∀ c ∈ σ', (∀ u ≠ v, c u ∈ L u) ∧ c v = α v) ∧
  (∀ c ∈ σ', ∀ ⦃u w⦄, u ≠ v → w ≠ v → G.Adj u w → c u ≠ c w) ∧
  σ'.IsChain (fun c₁ c₂ => ∃! u, u ≠ v ∧ c₁ u ≠ c₂ u ∧ c₁ v = c₂ v)
