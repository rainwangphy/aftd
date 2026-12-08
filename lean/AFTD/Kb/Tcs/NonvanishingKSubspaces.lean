import AFTD.Prelude
import AFTD.Kb.Tcs.FlatWitness
import AFTD.Kb.Tcs.LinearKSubspaces

/-!
# nonvanishing_k_subspaces

Topic: cryptography   Node: 6bed37a35339

Provenance: formalization of a published result. Source: arXiv:2612.07480, Section 2

The Finset of all submodules U in linear_k_subspaces n k whose witness flat_witness F (U : Set (Fin n → ZMod 2)) is nonzero.
-/

/-- The Finset of nonvanishing k-dimensional linear subspaces with respect to F. -/
noncomputable def nonvanishing_k_subspaces {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (k : ℕ) : Finset (Submodule (ZMod 2) (Fin n → ZMod 2)) := by
  classical
  exact Finset.filter (fun U => flat_witness F (U : Set (Fin n → ZMod 2)) ≠ 0) (linear_k_subspaces n k)
