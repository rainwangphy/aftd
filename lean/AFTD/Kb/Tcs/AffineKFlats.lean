import AFTD.Prelude

/-!
# affine_k_flats

Topic: cryptography   Node: 36f34fc9987a

Provenance: formalization of a published result. Source: arXiv:2612.07480, Section 2

The Finset of all affine subspaces A of (Fin n → ZMod 2) over ZMod 2 such that A ≠ ⊥ and Module.finrank (ZMod 2) A.direction = k.
-/

/-- The Finset of all non-empty k-dimensional affine subspaces (k-flats) of (Fin n → ZMod 2). -/
noncomputable def affine_k_flats (n k : ℕ) : Finset (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) := by
  classical
  exact Finset.filter (fun A => A ≠ ⊥ ∧ Module.finrank (ZMod 2) A.direction = k) Finset.univ
