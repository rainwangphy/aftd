import AFTD.Prelude
import AFTD.Kb.Tcs.IsLooseTriangle

/-!
# has_triangle

Topic: combinatorics   Node: 7fceb4ce28ea

Provenance: formalization of a published result. Source: arXiv:2612.50041 lines 119-120

A hypergraph with edge set H : Set (Finset V) contains a triangle if there exist three edges in H forming a loose triangle.
-/

/-- A hypergraph contains a triangle if there exist three edges forming a loose triangle. -/
def has_triangle {V : Type*} [DecidableEq V] (H : Set (Finset V)) : Prop := ∃ e₁ ∈ H, ∃ e₂ ∈ H, ∃ e₃ ∈ H, is_loose_triangle e₁ e₂ e₃
