import AFTD.Prelude
import AFTD.Kb.Tcs.FlatWitness
import AFTD.Kb.Tcs.AffineKFlats

/-!
# num_nonvanishing_k_flats

Topic: cryptography   Node: 0898d3f4cb53

Provenance: formalization of a published result. Source: arXiv:2612.07480, Section 2

The cardinality of the Finset of all affine subspaces A in affine_k_flats n k whose witness flat_witness F (A : Set (Fin n → ZMod 2)) is nonzero.
-/

/-- The number ν_k(F) of nonvanishing k-flats of (Fin n → ZMod 2) with respect to F. -/
noncomputable def num_nonvanishing_k_flats {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (k : ℕ) : ℕ := by
  classical
  exact (Finset.filter (fun A => flat_witness F (A : Set (Fin n → ZMod 2)) ≠ 0) (affine_k_flats n k)).card
