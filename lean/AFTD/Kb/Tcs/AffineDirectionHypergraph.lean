import AFTD.Prelude
import AFTD.Kb.Tcs.AffineDirectionEdge

/-!
# affine_direction_hypergraph

Topic: combinatorics   Node: 45c46898defd

Provenance: formalization of a published result. Source: scout/2612-50041-linear-hypergraphs-without-triangles-and-wickets-via-finite.md:211

For a field F with decidable equality, a dimension d : ℕ, a finite subset A : Finset F of labels, and a subset S : Set (Fin d → F) of directions, the affine direction hypergraph affine_direction_hypergraph A S is the family of hyperedges in Set (Finset (F × (Fin d → F))) consisting of all edges affine_direction_edge A x s for base vectors x : Fin d → F and direction vectors s : Fin d → F with s ∈ S.
-/

/-- The affine direction hypergraph H(A, S) with edges {(a, x + a • s) : a ∈ A} for x ∈ F^d and s ∈ S. -/
def affine_direction_hypergraph {F : Type*} [Field F] [DecidableEq F]
    {d : ℕ} (A : Finset F) (S : Set (Fin d → F)) : Set (Finset (F × (Fin d → F))) := { e | ∃ (x : Fin d → F) (s : Fin d → F), s ∈ S ∧ e = affine_direction_edge A x s }
