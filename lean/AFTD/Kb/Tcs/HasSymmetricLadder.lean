import AFTD.Prelude
import AFTD.Kb.Tcs.IsSymmetricLadder

/-!
# has_symmetric_ladder

Topic: learning   Node: 94f5f64508bd

Provenance: formalization of a published result. Source: arXiv:2612.17912 Definition 2.8(2)

A set B ⊆ V has a symmetric n-ladder in a bipartite graph with relation E if there exist u : Fin n → U and b : Fin (n + 1) → V with b j ∈ B for all j such that (u, b) is a symmetric n-ladder.
-/

/-- A set B ⊆ V contains the leaves of a symmetric n-ladder in (U, V; E). -/
def has_symmetric_ladder {U V : Type*} (E : U → V → Prop) (B : Set V) (n : ℕ) : Prop := ∃ (u : Fin n → U) (b : Fin (n + 1) → V), (∀ j, b j ∈ B) ∧ is_symmetric_ladder E u b
