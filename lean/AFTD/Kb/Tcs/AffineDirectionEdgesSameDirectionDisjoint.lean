import AFTD.Prelude
import AFTD.Kb.Tcs.AffineDirectionEdge

/-!
# affine_direction_edges_same_direction_disjoint

Topic: combinatorics   Node: e150b65baa95

Provenance: helper lemma. arXiv:2612.50041, Construction 2.2

Let F be a field with decidable equality and V an F-module with decidable equality. For any finite set A of labels in F, any base vectors x₁, x₂ in V, and any direction s in V, either x₁ = x₂ or the edges affine_direction_edge A x₁ s and affine_direction_edge A x₂ s are disjoint.
-/

/-- Two affine direction edges with the same direction are either equal or disjoint. -/
theorem affine_direction_edges_same_direction_disjoint
    {F V : Type*} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V] [DecidableEq V]
    (A : Finset F) (x₁ x₂ : V) (s : V) :
    x₁ = x₂ ∨ Disjoint (affine_direction_edge A x₁ s) (affine_direction_edge A x₂ s) := by
  by_cases h : Disjoint (affine_direction_edge A x₁ s) (affine_direction_edge A x₂ s)
  · exact Or.inr h
  · left
    rw [Finset.not_disjoint_iff] at h
    rcases h with ⟨⟨a, v⟩, h1, h2⟩
    unfold affine_direction_edge at h1 h2
    rw [Finset.mem_image] at h1 h2
    rcases h1 with ⟨a₁, ha₁, h1'⟩
    rcases h2 with ⟨a₂, ha₂, h2'⟩
    injection h1' with ea1 ev1
    injection h2' with ea2 ev2
    subst ea1 ea2
    rw [← ev1] at ev2
    exact (add_right_cancel ev2).symm
