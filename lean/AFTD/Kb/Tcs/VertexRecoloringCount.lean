import AFTD.Prelude

/-!
# vertex_recoloring_count

Topic: graphs   Node: 15311b0abcec

Provenance: formalization of a published result. Source: arXiv:2612.08268, Section 2

The number of steps in a sequence of colorings that recolor a designated vertex v.
-/

/-- The number of steps in a recoloring sequence that change the color of vertex v. -/
def vertex_recoloring_count {V C : Type*} [DecidableEq C] (σ : List (V → C)) (v : V) : ℕ := ((σ.zip σ.tail).filter (fun (c₁, c₂) => c₁ v ≠ c₂ v)).length
