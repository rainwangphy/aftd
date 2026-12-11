import AFTD.Prelude

/-!
# PolyhedralExtension

Topic: integer_programming   Node: d6c852a326ff

Provenance: formalization of a published result. Source: arXiv:2612.14834 Section 2.2

An extension of size r of a subset P of ℝ^m is a polyhedron in an affine subspace L of ℝ^d defined by r affine inequalities g_k(y) ≥ 0, together with an affine projection π : ℝ^d → ℝ^m such that π maps the polyhedron onto P.
-/

/-- A polyhedral extension of size r of a subset P of ℝ^m. -/
structure PolyhedralExtension {m : ℕ} (P : Set (Fin m → ℝ)) (r : ℕ) where
  d : ℕ
  L : AffineSubspace ℝ (Fin d → ℝ)
  g : Fin r → (Fin d → ℝ) →ᵃ[ℝ] ℝ
  π : (Fin d → ℝ) →ᵃ[ℝ] (Fin m → ℝ)
  proj_eq : π '' {y ∈ (L : Set (Fin d → ℝ)) | ∀ k, 0 ≤ g k y} = P
