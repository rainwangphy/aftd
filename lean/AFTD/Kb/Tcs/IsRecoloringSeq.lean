import AFTD.Prelude
import AFTD.Kb.Tcs.IsProperListColoring
import AFTD.Kb.Tcs.IsRecoloringStep

/-!
# is_recoloring_seq

Topic: graphs   Node: fc2dd0e4a88f

Provenance: formalization of a published result. Source: arXiv:2612.08268, Section 2

A recoloring sequence on G for list assignment L from coloring α to β is a non-empty list of colorings σ : List (V → C) starting at α and ending at β, such that every coloring in σ is a proper L-coloring of G and consecutive colorings differ at exactly one vertex.
-/

/-- A recoloring sequence from α to β is a nonempty list of proper L-colorings starting at α, ending at β, in which adjacent colorings differ at exactly one vertex. -/
def is_recoloring_seq {V C : Type*} [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) (L : V → Finset C) (α β : V → C) (σ : List (V → C)) : Prop := σ ≠ [] ∧
  σ.head? = some α ∧
  σ.getLast? = some β ∧
  (∀ c ∈ σ, is_proper_list_coloring G L c) ∧
  σ.IsChain is_recoloring_step
