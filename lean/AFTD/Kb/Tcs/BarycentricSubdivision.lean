import AFTD.Prelude

/-!
# barycentric_subdivision

Topic: combinatorics   Node: 9b6c7a609c20

Provenance: formalization of a published result. Source: arXiv:2612.13068, Section 2

For an abstract simplicial complex Y of type AbstractSimplicialComplex V, its barycentric subdivision barycentric_subdivision Y is the bundled AbstractSimplicialComplex on the vertex subtype {s : Finset V // s ∈ Y} whose faces are finite nonempty chains of faces of Y under inclusion.
-/

/-- The barycentric subdivision of an abstract simplicial complex Y is the bundled AbstractSimplicialComplex on {s : Finset V // s ∈ Y} whose faces are finite nonempty chains under inclusion. -/
def barycentric_subdivision {V : Type*} (Y : AbstractSimplicialComplex V) :
    AbstractSimplicialComplex {s : Finset V // s ∈ Y} where
  faces := { T | T.Nonempty ∧ ∀ a ∈ T, ∀ b ∈ T, a.1 ⊆ b.1 ∨ b.1 ⊆ a.1 }
  isRelLowerSet_faces := by
    intro T hT
    refine ⟨hT.1, fun S hST hS => ⟨hS, fun a ha b hb => hT.2 a (hST ha) b (hST hb)⟩⟩
  singleton_mem v := by
    refine ⟨Finset.singleton_nonempty _, ?_⟩
    intro a ha b hb
    simp only [Finset.mem_singleton] at ha hb
    rw [ha, hb]
    exact Or.inl (subset_refl _)
